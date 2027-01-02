# Erdős Problem 766: partial results

`f(n;k,l) = min ex(n;G)` over graphs `G` with `k` vertices and `l` edges, `k < l <= k^2/4`, `k` fixed, `n -> infinity`.
Constants may depend on `k`. This is the fixed-graph function of `statement.md`, not the host-dependent forcing number.

## Results

Write `l = k-2+t`, so `k < l <= 2k-4` means `3 <= t <= k-2`.

**Theorem A (estimates).** For `3 <= t <= k-2` (and `l <= k^2/4`) there are `c, C > 0` depending on `k` with

    c n^{1+(t-1)/(k+t-3)} (log n)^{1/(k+t-3)}  <=  f(n;k,k-2+t)  <=  C n^{1+1/(1+floor((k-2)/t))}.

The lower bound, in the form `c n^{2-(k-2)/(l-1)} (log n)^{1/(l-1)}`, holds for every `l` with `k < l <= k^2/4`.

**Corollary B (strict jumps).** Let `k < l <= 2k-4`, `t = l-k+2`, `q = floor((k-2)/t)`. For every `l'` with
`k-1+ceil((k-2)/q) <= l' <= k^2/4` we have `f(n;k,l) = o(f(n;k,l'))`.
In particular, if `t` divides `k-2` and `l+1 <= k^2/4`, then `f(n;k,l) = o(f(n;k,l+1))`, so
`f(n;k,l) < f(n;k,l+1)` for large `n`. The step from `l = 2k-4` to `2k-3` (`t = k-2`) is one such case.

**Theorem C (k = 6).** For large `n`, `f(n;6,7) < f(n;6,8) < f(n;6,9)`. This is the whole range `6 < l <= 9`,
so the answer to the monotonicity question is yes for `k = 6`.
(For `k <= 5` the range contains at most one value of `l`, so there is nothing to prove.)

**Theorem G (k = 7).** For all sufficiently large \(n\),
\(f(n;7,8)<f(n;7,9)<f(n;7,10)<f(n;7,11)<f(n;7,12)\).
Moreover \(f(n;7,10)=(\sqrt3/2+o(1))n^{3/2}\).

**Eight vertices.** Theorems H–J and edge transitivity settle \(9\to10\), \(10\to11\), \(11\to12\), \(12\to13\), \(13\to14\) and \(15\to16\). The remaining comparison is \(14\to15\). The spectral support-capacity estimate gives an unconditional fourteen-edge upper coefficient below \(0.536348\).

**Nine through thirteen vertices.** At \(k=9\), the steps \(10\to11\), \(11\to12\), \(12\to13\) and \(16\to17\) are strict. At \(k=10\) the steps \(12\to13\) and \(13\to14\) are strict. At \(k=11\) the steps \(12\to13\), \(14\to15\) and \(15\to16\) are strict. The five previously claimed \(3k-12\to3k-11\) comparisons for \(9\le k\le13\) remain unresolved here. See the correction at the [nine-vertex section](#the-fifteen-to-sixteen-step-on-nine-vertices).

**Twelve vertices.** The step \(17\to18\) is strict. Allowing a second witness on the new path from the eleven-vertex argument preserves the leading coefficient \(1/2\). A two-fold lift of a \(C_4\)-free graph in which every edge block has three edges handles the exceptional eighteen-edge pattern.

**Sharp pattern estimates.** Theorems V and W determine the leading coefficients for bipartite patterns with one side of maximum degree two and for a family formed by stars with subdivided connections between their leaves. Theorem X determines the leading coefficient for forbidding both fourteen-edge deletions of \(K_{4,4}-e\).

**General \(k\).** Strictness beyond these cases is known here for the jumps in Corollary B, the top step, and selected additional comparisons. The cycle-rank-five bound gives the \(20\to21\) step at \(k=17\) and \(30\to31\) at \(k=27\). Matching estimates for general \(l\) remain open.

## Cited theorems

* **[BK]** T. Bohman, P. Keevash, *The early evolution of the H-free process*, Invent. Math. 181 (2010) 291-336.
  If `H` is strictly 2-balanced, i.e. `(e(F)-1)/(v(F)-2) < (e(H)-1)/(v(H)-2)` for all proper subgraphs `F` with
  `v(F) >= 3` (here `H` is bipartite and contains a cycle), then
  `ex(n;H) >= c n^{2-(v(H)-2)/(e(H)-1)} (log n)^{1/(e(H)-1)}`.
* **[FS]** R. Faudree, M. Simonovits, *On a class of degenerate extremal graph problems*, Combinatorica 3 (1983) 83-93.
  If `θ_{s,t}` is the union of `t` internally disjoint paths of length `s` with common ends, then
  `ex(n;θ_{s,t}) = O_{s,t}(n^{1+1/s})`, `s >= 2`. (For `s = 2` this is Kővári-Sós-Turán for `K_{2,t}`.)
* **[F]** Z. Füredi, *New asymptotics for bipartite Turán numbers*, J. Combin. Theory Ser. A 75 (1996) 141-144.
  \(\operatorname{ex}(n;K_{2,r+1})=(\sqrt r/2+o(1))n^{3/2}\) for fixed \(r\ge1\).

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
`ex(n;G) >= ex(n;H) >= c n^{2-1/m}(log n)^{1/(e(H)-1)} >= c n^{2-(k-2)/(l-1)}(log n)^{1/(l-1)}`.
There are finitely many `G`, so the constant can be chosen uniformly. With `l = k-2+t` the exponent is `1+(t-1)/(k+t-3)`. ∎

## Proof of Corollary B

Let `t' = l'-k+2`. The lower bound for `l'` is `c n^{1+(t'-1)/(k+t'-3)}(log n)^δ` and the upper bound for `l` is
`C n^{1+1/(1+q)}`. The ratio tends to infinity as soon as `1/(1+q) <= (t'-1)/(k+t'-3)`, that is
`k-2 <= q(t'-1)`, that is `t' >= 1+ceil((k-2)/q)`, that is `l' >= k-1+ceil((k-2)/q)`.
If `t | k-2`, then `(k-2)/q = t` and the condition is `l' >= k-1+t = l+1`. ∎

(The logarithmic factor matters: when `t | k-2`, the upper exponent for `l` equals the lower exponent for `l+1`.)

The same lower bound separates any step \(l\to l+1\) for which an \(l\)-edge pattern on \(k\) vertices has extremal number \(O(n^{2-(k-2)/l})\). At equality of the polynomial exponents, the factor \((\log n)^{1/l}\) gives the strict gap.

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

## Theorem D. The step from eight to nine edges on seven vertices

For sufficiently large \(n\),
\[
f(n;7,8)<f(n;7,9),
\qquad
f(n;7,8)\le\bigl(\sqrt{32/73}+o(1)\bigr)n^{3/2},
\qquad
f(n;7,9)\ge\bigl(1/\sqrt2-o(1)\bigr)n^{3/2}.
\]
The steps from ten to eleven and from eleven to twelve follow from Corollary B and the edge-transitivity of \(K_{3,4}\), respectively. Theorem G proves the step from nine to ten.

**Proof.** The domino \(D\) on six vertices and seven edges, with one pendant edge attached, gives the asserted upper bound for \(f(n;7,8)\) by Lemmas 1 and 3. For the lower bound, a nonbipartite nine-edge pattern has a quadratic extremal number lower bound from the complete bipartite graph. Any bipartite nine-edge pattern with parts of sizes \(2,5\) contains \(K_{2,3}\). In parts of sizes \(3,4\), the three missing cross-edges must use different rows and different columns to avoid \(K_{2,3}\). Indeed every two rows must together miss at least two columns. If one row misses no column, each of the other two must miss at least two. So all three rows miss exactly one, and their missing columns must be distinct. It follows that the only \(K_{2,3}\)-free bipartite nine-edge pattern on seven vertices is \(Q_3-v\), the cube with one vertex deleted. For the patterns containing \(K_{2,3}\), the desired lower bound is Füredi's asymptotic for \(K_{2,3}\).

To bound the remaining pattern, let \(B\) be any \(C_4\)-free graph and replace each vertex by two independent twins, joining twin sets completely for each edge of \(B\). This graph is \(Q_3-v\)-free. Write the three vertices on the smaller side of \(Q_3-v\) as \(x_1,x_2,x_3\). On the other side there is a common neighbor \(z\) and a distinct additional neighbor \(z_{ij}\) for each pair \(x_i,x_j\). In the twin blow-up, if \(x_i,x_j\) project to distinct vertices of \(B\), then the two common neighbors \(z,z_{ij}\) must project to the same vertex of \(B\). Otherwise these four images form a \(C_4\). Among \(x_1,x_2,x_3\) at least two pairs project to distinct vertices, since each fiber has size two. Consequently \(z\) and at least two different \(z_{ij}\) project to the same vertex, a contradiction. This is the \(k=3\) case of the blow-up construction for \(U^+(k,2,1)\) recorded by [Füredi and Simonovits, Section 7.3](https://www.renyi.hu/~miki/FureSimSurvC.pdf#page=70).

Take \(B\) on \(\lfloor n/2\rfloor\) vertices with \((1/2+o(1))\lfloor n/2\rfloor^{3/2}\) edges using the classical \(C_4\)-free lower bound, and pad the blow-up with one isolated vertex if needed. The edge count is \((1/\sqrt2+o(1))n^{3/2}\). Since \(\sqrt{32/73}<1/\sqrt2\), the strict comparison follows. ∎

**Reduction of the remaining seven-vertex step.** Define \(J_{\mathrm{row}}\) to be \(K_{3,4}\) minus two edges with their common endpoint on the three-vertex side. Define \(J_{\mathrm{dis}}\) to be \(K_{3,4}\) minus two disjoint edges. Then proving \(f(n;7,9)<f(n;7,10)\) for all sufficiently large \(n\) is equivalent to proving both \(f(n;7,9)<\operatorname{ex}(n;J_{\mathrm{row}})\) and \(f(n;7,9)<\operatorname{ex}(n;J_{\mathrm{dis}})\) eventually.

Indeed the ten-edge bipartite candidates are \(K_{2,5}\) and the three types of two-edge deletions from \(K_{3,4}\). The type with both deletions incident to the same vertex on the four-vertex side contains \(K_{3,3}\), whose extremal number is \(\Omega(n^{5/3})\) by Brown's construction. Nonbipartite candidates likewise have a larger exponent. The nine-edge graph obtained by attaching one leaf to \(K_{2,4}\) gives \(f(n;7,9)\le(\sqrt3/2+o(1))n^{3/2}\), using Lemma 1 and Füredi's \(K_{2,4}\) asymptotic. Thus \(K_{2,5}\), whose leading coefficient is one, also gives strict inequality. Only \(J_{\mathrm{row}}\) and \(J_{\mathrm{dis}}\) remain. The former contains \(K_{2,4}\), while the latter contains \(Q_3-v\).

## Theorem E. A smaller upper constant and the nine-to-ten step on a subsequence

For every \(n\),
\[
\operatorname{ex}(n;K_{3,3}-e)\le \frac{2}{\sqrt7}n^{3/2}+O(n).
\tag{1}
\]
In consequence \(f(n;7,9)\le(2/\sqrt7+o(1))n^{3/2}\), and the \(J_{\mathrm{row}}\) candidate is strictly above \(f(n;7,9)\) for all sufficiently large \(n\). For \(q=3^j\) and \(n=q^2/3\),
\[
\operatorname{ex}(n;J_{\mathrm{dis}})\ge
\bigl(\sqrt3/2-o(1)\bigr)n^{3/2}.
\tag{2}
\]
Consequently all four comparisons for \(k=7\) hold along this sequence. Theorem G gives a different construction to handle every sufficiently large \(n\).

**Proof of (1).** In a graph \(G\) with \(n\) vertices and \(e_G\) edges and no \(K_{3,3}-e\), write \(c(x,y)\) for pair codegree. A pair of codegree at least three is heavy. Call an incidence from a heavy pair \(\{x,y\}\) to a pair \(\{a,b\}\) of its common neighbors good if \(c(a,b)=2\). Each codegree-two pair receives at most one good incidence because its two common neighbors identify the sending pair.

Suppose an incidence is not good. A third common neighbor \(z\) of \(a,b\) must be the only vertex in \(N(x)\cap N(y)\setminus\{a,b\}\). Otherwise take \(c\) in that last set with \(c\ne z\). The classes \(\{x,y,z\}\) and \(\{a,b,c\}\) then give \(K_{3,3}-e\). Thus \(c(x,y)=3\), and \(x,a,y,b\) form a 4-cycle inside the neighborhood of \(z\). Every such 4-cycle in a vertex neighborhood lies in a component on exactly four vertices, since a 4-cycle with a pendant edge in a neighborhood gives \(K_{3,3}-e\) together with the root. That neighborhood has \(O(\deg z)\) 4-cycles. Each such 4-cycle and root account for at most two bad incidences, by choosing which opposite pair sends the incidence. Therefore if \(s_2\) counts codegree-two pairs,
\[
\sum_{\{x,y\}:c(x,y)\ge3}\binom{c(x,y)}2\le s_2+O(e_G).
\]
For every \(c\ge3\), \(7(c-2)\le2(\binom c2+1)\), since the difference is \((c-4)^2\). Thus
\[
\sum_{v}\binom{\deg(v)}2=\sum_{x<y}c(x,y)
 \le 2\binom n2+\frac27\left(\sum_{\{x,y\}:c(x,y)\ge3}\binom{c(x,y)}2
          +\#\{\text{heavy pairs}\}\right)
 \le \frac{16}{7}\binom n2+O(e_G).
\]
Cauchy's inequality gives \(2e_G^2/n-e_G\) as a lower bound on the first sum, proving (1). Attaching one leaf to \(K_{3,3}-e\) yields the desired nine-edge pattern by Lemma 1.

**Proof of (2).** Use the additive-quotient graph of [Füredi and Simonovits, Construction 3.17](https://www.renyi.hu/~miki/FurediSimW.pdf#page=34), allowing first coordinate zero. Work over \(\mathbb F_q\) for \(q=3^j\), and put \(U=\mathbb F_3\subseteq\mathbb F_q\) as an additive subgroup. Vertices are \((a,b+U)\) with \(a,b\in\mathbb F_q\), and distinct \((a,b+U)\) and \((x,y+U)\) are adjacent when
\[
b+y+U=ax+U.
\]
The graph has \(n=q^2/3\) vertices and degree \(q\) at each vertex up to a possible discarded loop, since there is exactly one possible coset \(y+U\) for each \(x\). Thus it has at least \((q-1)n/2\) edges.

For a fixed vertex \((a,b+U)\), label its neighbors by their first coordinates. A vertex \((c,d+U)\) with \(c\ne a\) has common neighbors with it only at coordinates \(x\) satisfying
\[
(a-c)x+U=b-d+U .
\]
This is an affine line of three elements in the \(\mathbb F_3\)-vector space \(\mathbb F_q\). It gives exactly three common neighbors unless some were removed by discarding loops. If \(a=c\) for distinct vertices, they have no common neighbors. In \(J_{\mathrm{dis}}\) the full row shares three neighbors with each of the two deficient rows. Those two triples share the two full columns and have different third columns. This would give two distinct affine lines through the same two first coordinates, which is impossible. The graph is \(J_{\mathrm{dis}}\)-free, proving (2). ∎

For fixed \(a>16/21\) and \(b<(21/16)^{1/3}\), with \(a\le1\le b\), the comparisons also hold for all sufficiently large \(n\) in \([a q^2/3,b q^2/3]\). Below the construction order, a uniformly chosen induced subgraph yields the coefficient \((\sqrt3/2)\sqrt{n/(q^2/3)}-o(1)\). Above it, padding with isolated vertices gives the coefficient \((\sqrt3/2)((q^2/3)/n)^{3/2}-o(1)\). Both exceed \(2/\sqrt7\) on the stated intervals.

Theorem G below removes the restriction on \(n\).

## Theorem F. Sharp upper coefficient for the two remaining ten-edge patterns

For \(J=J_{\mathrm{dis}}\),
\[
\operatorname{ex}(n;J)\le \frac{\sqrt3}{2}n^{3/2}+O(n),
\qquad
\limsup_{n\to\infty}\frac{\operatorname{ex}(n;J)}{n^{3/2}}
=\frac{\sqrt3}{2}.
\]
For each fixed \(s\ge4\), let \(F_s\) be \(K_{2,s}\) with one extra vertex on the two-vertex side adjacent to two vertices of the \(s\)-vertex side. Then
\[
\operatorname{ex}(n;F_s)=\left(\frac{\sqrt{s-1}}2+o(1)\right)n^{3/2}.
\]
In particular, \(F_4=J_{\mathrm{row}}\).

### The disjoint deletions

Let \(G\) be \(J\)-free, and put \(m=e(G)\) and \(c(x,y)=|N(x)\cap N(y)|\). For each pair \(\{x,y\}\) with \(c(x,y)\ge4\), put \(S=N(x)\cap N(y)\) and consider its incidences with unordered pairs \(\{a,b\}\subset S\). An incidence is good if \(c(a,b)=2\). Each pair of codegree two is the recipient of at most one good incidence, since its common neighbors identify the sending pair.

Call an incidence exceptional if some \(z\in S\) is adjacent to \(a,b\). Then \(x,a,y,b\) form a 4-cycle in \(G[N(z)]\). For every root \(z\), the graph \(L=G[N(z)]\) is \(K_{2,4}\)-free, since a copy there together with \(z\) would give \(K_{3,4}\) in \(G\). Also \(L\) excludes a 4-cycle with a distinct external leaf attached to each of two opposite vertices. Such a pattern, together with \(z\) as the full row, gives \(J\).

Every 4-cycle in \(L\) therefore has a vertex of degree at most four in \(L\). Otherwise two opposite vertices on it each have at least two neighbors off the cycle, so they can be given distinct external leaves. Each vertex of degree at most four lies in at most \(3\binom42\) 4-cycles, by choosing its two neighbors on the cycle and using that their codegree in \(L\) is at most three. Thus \(L\) contains \(O(|N(z)|)\) 4-cycles. A cycle rooted at \(z\) accounts for at most two exceptional incidences, according to which opposite pair sends the incidence. Summing over \(z\), the number of exceptional incidences is \(O(m)\).

For a fixed sending pair \(\{x,y\}\), consider the sets \(T_z=S\cap N(z)\) for \(z\notin S\cup\{x,y\}\) with \(|T_z|\ge2\). Every \(T_z\) has size at most three, since four common neighbors of \(x,y,z\) give \(K_{3,4}\). If \(T_z,T_w\) intersect and their union has size at least three, choose \(a\) in their intersection and distinct \(b\in T_z\setminus\{a\}\) and \(d\in T_w\setminus\{a\}\). Then the three rows \(a,b,d\) and the four columns \(x,y,z,w\) give \(J\). Thus the distinct sets \(T_z\) are disjoint. They cover at most \(|S|\) unordered pairs of \(S\), since \(\binom{|T_z|}{2}\le |T_z|\) for each of their possible sizes. Every incidence that is neither good nor exceptional is covered by one of these sets.

Writing \(s_2\) for the number of codegree-two pairs gives
\[
\sum_{\{x,y\}:c(x,y)\ge4}\left(\binom{c(x,y)}2-c(x,y)\right)\le s_2+O(m).
\]
For \(c\ge4\), \(c-3\le\binom c2-c\). Summing the codegrees with baseline three, and subtracting the unit deficit from each codegree-two pair, yields
\[
\frac{2m^2}{n}-m\le\sum_v\binom{\deg(v)}2
=\sum_{\{x,y\}}c(x,y)\le 3\binom n2+O(m).
\]
Solving the quadratic gives the asserted upper bound. Theorem E gives the matching limit superior.

### The same-row deletions and their extension

Let \(G\) be \(F_s\)-free. This time use all sending pairs of codegree at least \(s\), with the same definition of good incidence. If an incidence from \(\{x,y\}\) to \(\{a,b\}\) is not good, take \(z\in N(a)\cap N(b)\setminus\{x,y\}\). If \(S=N(x)\cap N(y)\) has \(s\) vertices other than \(z\), including \(a,b\), they give \(F_s\) with rows \(x,y,z\). It follows that \(|S|=s\) and \(z\in S\). Again there is a 4-cycle in \(G[N(z)]\). This neighborhood cannot contain a 4-cycle with \(s-2\) distinct external leaves attached to one of its vertices. With \(z\) as one full row and the leaf-bearing vertex as the other, that pattern gives \(F_s\). Each vertex on a 4-cycle in \(G[N(z)]\) therefore has degree at most \(3+(s-3)=s\) in that graph. There are \(O_s(|N(z)|)\) such cycles, so the total number of incidences that are not good is \(O_s(m)\).

We obtain \(\sum_{\{x,y\}:c(x,y)\ge s}\binom{c(x,y)}2\le s_2+O_s(m)\). Summing codegrees with baseline \(s-1\), each heavy pair contributes an excess of at most \(\binom{c(x,y)}2\) and each codegree-two pair has a deficit \(s-3\ge1\). Hence \(\sum_{\{x,y\}}c(x,y)\le(s-1)\binom n2+O_s(m)\). The same quadratic bound now gives \(\operatorname{ex}(n;F_s)\le(\sqrt{s-1}/2)n^{3/2}+O_s(n)\). The matching first-order lower bound follows from \(K_{2,s}\subset F_s\) and [Füredi's asymptotic](https://doi.org/10.1006/jcta.1996.0067).

## Theorem G. The full seven-vertex monotonicity case

The ten-edge pattern \(J=K_{3,4}\) with two disjoint edges removed satisfies
\[
\operatorname{ex}(n;J)=\left(\frac{\sqrt3}{2}+o(1)\right)n^{3/2}
\quad(n\to\infty).
\]
Consequently \(f(n;7,10)=(\sqrt3/2+o(1))n^{3/2}\), and every step of the monotonicity question for \(k=7\) holds for all sufficiently large \(n\).

### Construction at primes congruent to one modulo three

Let \(p\equiv1\pmod 3\) be prime, choose a primitive cube root of unity \(\omega\in\mathbb F_p\), and work in \(\mathrm{PG}(2,p)\). Put \(T=\operatorname{diag}(1,\omega,\omega^2)\). Write \(L_u\) for the polar line of the projective point \(u\) under the nondegenerate symmetric bilinear form
\[
B(u,v)=u_0v_0+u_1v_2+u_2v_1 .
\]
Since \(B(Tu,Tv)=B(u,v)\), \(T L_u=L_{Tu}\). Restrict to the points with all three coordinates nonzero and use their \(T\)-orbits as vertices. Each orbit has size three, giving \(N_p=(p-1)^2/3\) vertices. Join two distinct orbits \(A,C\) if \(L_a\) meets \(C\) at exactly one point, for \(a\in A\). The condition is independent of the representative \(a\), by equivariance. It is symmetric since \(B(a,T^ic)=0\) if and only if \(B(c,T^{-i}a)=0\).

For any representative \(a\), \(L_a\) has at least \(p-2\) points outside the coordinate axes. If \(L_a\) meets an orbit twice, each point in that intersection lies also on \(T L_a\) or \(T^2L_a\). These are lines distinct from \(L_a\), since a line fixed by this diagonal map has an equation supported on just one coordinate, whereas the equation of \(L_a\) has three nonzero coefficients. Their intersections with \(L_a\) eliminate at most two points. Discarding also the possible self-edge, the degree is at least \(p-5\). Thus the edge count is at least \(N_p(p-5)/2\).

### Excluding the forbidden pattern

Use uppercase letters for orbits and lowercase letters for their point representatives. Fix two different vertices \(P,Q\). For chosen \(p_0\in P\) and \(q_0\in Q\), every common neighbor of \(P,Q\) has a unique representative on \(L_{p_0}\). Its own polar line then passes through \(p_0\) and exactly one of \(q_0,Tq_0,T^2q_0\). There are therefore at most three common neighbors, corresponding to the lines \(\overline{p_0\,T^i q_0}\) for \(i=0,1,2\), with at most one neighbor for each line.

Suppose a copy of \(J\) has \(P,Q\) as the two full columns and \(A,C,D\) as its rows, where \(A\) is the full row. We can take \(q_0\) to be the point of \(Q\) incident to the polar of the unique representative of \(A\) on \(L_{p_0}\), and label the other two rows so their polar lines are
\[
L_a=\overline{p_0\,q_0},\qquad
L_c=\overline{p_0\,Tq_0},\qquad
L_d=\overline{p_0\,T^2q_0}.
\]
The three polar lines of \(C\)'s representatives meet \(L_a\) at \(p_0\), \(q_0\), and the intersection with \(T L_c=\overline{Tp_0\,T^2q_0}\). Likewise, the three polar lines of \(D\)'s representatives meet \(L_a\) at \(p_0\), \(q_0\), and the intersection with \(T^2 L_d=\overline{T^2p_0\,Tq_0}\). All the intersections are defined because orbits \(A,C,D\) are distinct. Any common neighbor of \(A,C\) other than \(P,Q\) must be the orbit of the third intersection for \(C\), and likewise for \(A,D\).

Those two third intersections are the same point. Indeed, using nonzero vector representatives and cross products as line coefficients, the three lines
\(\overline{p_0\,q_0}\), \(\overline{Tp_0\,T^2q_0}\) and \(\overline{T^2p_0\,Tq_0}\) satisfy
\[
\sum_{i=0}^2 (T^i p_0)\mathbin{\times}(T^{-i}q_0)=0.
\]
Each coordinate is a difference of two terms involving distinct coordinate indices \(j,k\), and the corresponding coefficients sum to \(\sum_{i=0}^2\omega^{i(j-k)}=0\). This linear dependence makes the three lines concurrent. Hence the extra column adjacent to \(A,C\) and the extra column adjacent to \(A,D\) could not be distinct, as a copy of \(J\) requires.

### All orders and the remaining comparisons

The [prime number theorem for arithmetic progressions](https://kskedlaya.org/ant/chap-primes-in-ap.html) implies that the largest prime \(p\equiv1\pmod3\) with \(p\le 1+\sqrt{3n}\) satisfies \(p=(1-o(1))\sqrt{3n}\). Thus \(N_p=(1-o(1))n\) and \(N_p\le n\). Adding isolated vertices to the constructed graph gives the lower bound \((\sqrt3/2-o(1))n^{3/2}\) for \(\operatorname{ex}(n;J)\). The upper bound is Theorem F.

By the classification after Theorem D, among ten-edge patterns the two types \(J_{\mathrm{row}}\) and \(J\) now both have leading coefficient \(\sqrt3/2\). The \(K_{2,5}\) candidate has coefficient \(1\), and all the other candidates have extremal numbers of order at least \(n^{5/3}\). This proves the formula for \(f(n;7,10)\). Theorem E gives the smaller coefficient \(2/\sqrt7<\sqrt3/2\) for the upper bound on \(f(n;7,9)\). Theorem D gives \(8\to9\), Corollary B gives \(10\to11\), and \(11\to12\) follows because the only bipartite twelve-edge pattern is \(K_{3,4}\), whose edges are equivalent under automorphisms. In an extremal \(K_{3,4}\)-free graph, adding any missing edge creates \(K_{3,4}\), so the old graph contains \(K_{3,4}-e\). Thus \(\operatorname{ex}(n;K_{3,4}-e)<\operatorname{ex}(n;K_{3,4})\), and \(f(n;7,11)\le\operatorname{ex}(n;K_{3,4}-e)\). The nonbipartite twelve-edge patterns have quadratic lower bounds, so \(f(n;7,12)=\operatorname{ex}(n;K_{3,4})\) for large \(n\).

## Theorem H. The thirteen-to-fourteen step and estimates for eight vertices

Let \(H=K_{4,4}-M_3\), where \(M_3\) is a three-edge matching. For all sufficiently large \(n\),
\[
f(n;8,13)=\operatorname{ex}(n;H)=O(n^{8/5}),\qquad
f(n;8,14),\,f(n;8,15)=\Theta(n^{5/3}).
\]
In particular, \(f(n;8,13)=o(f(n;8,14))\). At the low end,
\[
 f(n;8,9)=\Theta(n^{4/3}),\qquad
 f(n;8,10),\, f(n;8,11)=\Theta(n^{3/2}).
\]
More precisely,
\[
f(n;8,10)\le(1/\sqrt2+o(1))n^{3/2},\qquad
(1/\sqrt2-o(1))n^{3/2}\le f(n;8,11)\le f(n;8,12)\le(1+o(1))n^{3/2}.
\]

**Thirteen through fifteen.** The Erdős–Simonovits bound for \(H\) gives \(\operatorname{ex}(n;H)=O(n^{8/5})\). The graph has one full row and one full column, with a \(C_6\) on the remaining rows and columns. This is the eight-vertex graph used to prove the cube upper bound in [Füredi–Simonovits, Theorem 7.2 and its application](https://www.renyi.hu/~miki/FurediSimW.pdf#page=65).

A bipartite graph on eight vertices with thirteen edges has part sizes \(3,5\) or \(4,4\). With sizes \(3,5\), the two missing edges leave at least three full columns, giving a \(K_{3,3}\). With sizes \(4,4\), if two missing edges meet, delete the row or column that contains them and a column or row covering the remaining missing edge. The remaining \(3\)-by-\(3\) submatrix is full. The only remaining case is \(H\), where three disjoint missing edges cannot all be covered by one row and one column. At fourteen or fifteen edges, there are even fewer missing edges, so the same argument always gives a \(K_{3,3}\). The [Brown lower bound](https://www.renyi.hu/~miki/FurediSimW.pdf#page=35) is \(\Omega(n^{5/3})\) for every pattern containing \(K_{3,3}\). Nonbipartite patterns have a quadratic lower bound. This proves the equality for thirteen edges and the lower bounds for fourteen and fifteen. For those two upper bounds, use \(K_{3,5}-e\) and \(K_{3,5}\), respectively, and the Kővári–Sós–Turán theorem.

**Nine through eleven.** The nine-edge upper bound follows from Theorem A with \(k=8,t=3\). A bipartite graph on eight vertices with nine edges has a cycle. If it has no \(C_4\) or \(C_6\), it has an eight-cycle, and the ninth edge is a chord that creates a \(C_4\), a contradiction. The known lower bounds for \(C_4\) and \(C_6\) therefore give \(\Omega(n^{4/3})\). A bipartite graph with ten edges has a \(C_4\): if its smaller side has size \(a\in\{2,3,4\}\), the sum of \(\binom{d(v)}{2}\) over the larger side is minimized when those degrees differ by at most one. At ten edges the respective minima are \(4,5,8\), each exceeding \(\binom a2\). For the upper bound at ten edges, attach three leaves to \(K_{2,3}\) and use Lemma 1.

With eleven edges, the only bipartite pattern avoiding \(K_{2,3}\) is \(Q_3-e\). Indeed, sizes \(2,6\) give a \(K_{2,3}\) immediately. With sizes \(3,5\), write the three row hole counts as \(a\le b\le c\), with \(a+b+c=4\). Avoiding a \(K_{2,3}\) requires \(a+b\ge3\), giving \(c\ge b\ge2\) and contradicting the sum. With sizes \(4,4\), a full row requires each other row to have at most two entries, giving at most ten edges, and the same holds for columns. Thus the graph of missing positions has degree sequence \(2,1,1,1\) on each side. If its two degree-two vertices are nonadjacent, the two degree-one row vertices adjacent to the degree-two column vertex miss the same single column. They share three neighbors in the original graph. Hence the degree-two vertices are adjacent, and the missing positions form a \(P_4\) and two disjoint edges, exactly the complement of \(Q_3-e\) inside \(K_{4,4}\).

The pattern \(Q_3-e\) contains \(Q_3-v\), by deleting an endpoint of the missing edge. Theorem D's blow-up construction supplies the lower coefficient \(1/\sqrt2\) for \(Q_3-e\), and the \(K_{2,3}\) asymptotic supplies it for the other patterns. The upper bound follows by taking \(Q_3-e\) as the pattern and using [Erdős–Simonovits, Corollary 7.4 of the survey](https://www.renyi.hu/~miki/FurediSimW.pdf#page=66).

**The twelve-to-thirteen comparison.** The twelve-edge upper bound follows from \(F_5\) in Theorem F. Theorem A gives a lower bound \(c\,n^{3/2}(\log n)^\delta\) at thirteen edges, since \(2-(8-2)/(13-1)=3/2\). Thus \(f(n;8,12)=o(f(n;8,13))\). Equivalently this is Corollary B with \(t=12-8+2=6\). Here \(\delta=1/12\) is valid directly for \(H=K_{4,4}-M_3\), which is strictly two-balanced with two-density \(2\). Its proper subgraphs on \(3,\dots,8\) vertices have at most \(2,4,6,8,10,12\) edges, respectively. The bounds at six and seven use the absence of \(K_{3,3}\) and minimum degree three in \(H\), respectively. The [Bohman–Keevash bound](https://arxiv.org/abs/0908.0429) therefore applies to \(H\) with the stated logarithmic exponent.

**The fourteen-to-fifteen comparison.** The only bipartite patterns with fifteen edges are \(K_{3,5}\) and \(K_{4,4}-e\). The deletion of any edge of \(K_{3,5}\) gives the same pattern. Adding any missing edge to an extremal \(K_{3,5}\)-free graph creates \(K_{3,5}\), so that graph already contains \(K_{3,5}-e\). Consequently \(f(n;8,14)\le\operatorname{ex}(n;K_{3,5}-e)<\operatorname{ex}(n;K_{3,5})\). The remaining comparison for this step is \(f(n;8,14)<\operatorname{ex}(n;K_{4,4}-e)\). The latter extremal number is itself \(\Theta(n^{5/3})\): use Brown for the lower bound, and for the upper bound apply the [Erdős–Simonovits extension theorem](https://www.renyi.hu/~miki/FurediSimW.pdf#page=65) to \(K_{1,1}*(K_{3,3}-e)\), using the \(O(n^{3/2})\) bound for \(K_{3,3}-e\) in Theorem E.

There is also a uniform exact lower comparison with the smaller complete bipartite graph:
\[
 \operatorname{ex}(n;K_{4,4}-e)\ge \operatorname{ex}(n;K_{3,3})+n-O(n^{2/3}).
\]
Deleting any vertex of \(K_{4,4}-e\) leaves a \(K_{3,3}\), so a universal vertex can be added to any \((n-1)\)-vertex \(K_{3,3}\)-free graph while avoiding \(K_{4,4}-e\). The bound follows because deleting a minimum-degree vertex from a \(K_{3,3}\)-free extremal graph loses at most \(2\operatorname{ex}(n;K_{3,3})/n=O(n^{2/3})\) edges. This does not bound the difference between \(f(n;8,14)\) and \(\operatorname{ex}(n;K_{3,3})\).

### A conditional extension to larger even orders

For \(k=2s\) with \(s\ge4\), every bipartite pattern with \(s^2-2\) edges contains \(K_{s-1,s-1}\). With equal parts, one can cover both missing positions by removing one row and one column. The only possible unequal part sizes are \(s-1,s+1\), with at most one missing position, which can be avoided by the choice of columns. On the other hand, removing a three-edge matching from \(K_{s,s}\) gives \(K_{s-3,s-3}*C_6\) in the notation of Erdős and Simonovits. Their [Theorem 7.2](https://www.renyi.hu/~miki/FurediSimW.pdf#page=65) and the \(C_6\) bound give
\[
f(n;2s,s^2-3)=O\!\left(n^{\,2-1/(s-3/2)}\right).
\]
For \(s=4\) this is the strict step in Theorem H. For larger \(s\), the same proof gives \(f(n;2s,s^2-3)=o(f(n;2s,s^2-2))\) if \(\operatorname{ex}(n;K_{s-1,s-1})=\omega(n^{2-1/(s-3/2)})\). That lower bound is an additional hypothesis.

## Theorem I. The ten-to-eleven step on eight vertices

Let \(F\) consist of a path \(a_1b_1a_2b_2a_3b_3a_4\) and a vertex \(x\) adjacent to all four \(a_i\). Then
\[
\operatorname{ex}(n;F)\le\left(\frac1{1+1/\sqrt3}+o(1)\right)n^{3/2}.
\]
The graph \(F\) has eight vertices and ten edges. Since \(1/(1+1/\sqrt3)<1/\sqrt2\), Theorem H gives \(f(n;8,10)<f(n;8,11)\) for all sufficiently large \(n\).

### Heavy common neighborhoods

Let \(G\) be an \(F\)-free graph with \(n\) vertices and \(m\) edges. Write \(c(u,v)=|N(u)\cap N(v)|\) and \(d(v)=|N(v)|\). Fix an integer \(K\ge20\). A pair of distinct vertices is heavy if its codegree is greater than \(K\), and light otherwise. For a vertex \(x\) put
\[
Y_x=\{y\ne x:c(x,y)>K\},\quad
T_x=\sum_{y\in Y_x}c(x,y),\quad
U_x=\bigcup_{y\in Y_x}(N(x)\cap N(y)),\quad o_x=|U_x|.
\]

We have \(T_x\le 3d(x)\) and \(|Y_x|\le 3d(x)/(K+1)\). To see this, consider the bipartite incidence graph with sides \(N(x)\) and \(Y_x\), joining \(a\) to \(y\) when \(a\in N(y)\). This graph uses separate copies if a vertex belongs to both sides. Repeatedly delete vertices of degree at most two on the first side or at most seven on the second. If any edges survive, take a surviving \(y\) on the second side. Among its at least eight surviving neighbors, there are two nonadjacent vertices \(b,c\) of \(G\), since a clique on eight vertices contains \(F\). Each of \(b,c\) has at least two surviving neighbors on the second side other than \(y\). Choose distinct such neighbors \(y_b,y_c\). Because \(b,c\) are nonadjacent in \(G\), neither of these choices coincides with \(b\) or \(c\). Choose a surviving first-side neighbor \(a\) of \(y_b\) outside \(\{b,c,y,y_b,y_c\}\), and then a surviving first-side neighbor \(d\) of \(y_c\) outside that set and \(\{a\}\). These choices are possible by the minimum degree of eight on the second side. The path \(a,y_b,b,y,c,y_c,d\), together with root \(x\), gives \(F\) on eight distinct vertices. Thus all incidences are deleted, giving
\[
T_x\le2d(x)+7|Y_x|\le2d(x)+\frac7{K+1}T_x.
\]
This yields the stated bounds.

### Edges supported in both directions

For an edge \(xv\), call the direction from \(x\) to \(v\) supported if \(v\in U_x\). We show that
\[
\sum_x o_x\le m+\frac{62m}{K+1}.
\tag{I.1}
\]
For fixed \(x\), let \(B_x\) be the graph on \(N(x)\) with an edge for every heavy pair. This graph has no (non-induced) path on four vertices. In such a path each of its three pairs would have more than \(K\) common neighbors in \(G\), so for each pair one could choose a different middle vertex outside the path and \(x\). That gives \(F\).

Fix \(y\in Y_x\) and put \(S=N(x)\cap N(y)\). At most two vertices of \(S\) are incident to an edge of \(B_x\) with neither endpoint equal to \(y\). Otherwise there are distinct such edges with distinct chosen endpoints in \(S\). If the edges are disjoint, join their chosen endpoints by a middle step witnessed by \(y\). The two heavy edges supply the other two steps of a four-tip path, with witnesses chosen outside the tips and \(x,y\), and distinct from one another. If the two edges meet, their three vertices form a path with at least one outer endpoint in \(S\). Extend the path from that endpoint to a new tip in \(S\), again using witness \(y\) for the added step and distinct witnesses for the two heavy steps. In each case the four tips and three witnesses with \(x\) form \(F\). The fact that \(|S|>K\) provides the new tip in the intersecting case.

If an edge \(xv\) is supported in both directions, take \(y\in Y_x\) with \(v\in S\). Reverse support means \(v\) has a heavy neighbor in \(B_x\). Cases where some such neighbor is different from \(y\) are covered by the preceding bound of two vertices per choice of \(x,y\). Over all \(x,y\) there are at most \(12m/(K+1)\) ordered edges of this type.

In the other case, that heavy neighbor is \(y\). Now \(x,v\in N(y)\), with both \(c(y,x)\) and \(c(y,v)\) greater than \(K\), so the edge \(xv\) lies in the subgraph of \(G[N(y)]\) induced by vertices with degree greater than \(K\) in the neighborhood. Every \(G[N(y)]\) is \(P_7\)-free: any seven-vertex path in it, together with \(y\), gives \(F\). By the Erdős–Gallai path bound, it has at most \((5/2)d(y)\) edges and therefore at most \(5d(y)/(K+1)\) vertices of degree greater than \(K\). Its induced subgraph on those high-degree vertices is also \(P_7\)-free, so it has at most \(25d(y)/(2(K+1))\) edges. After summing over \(y\), there are at most \(50m/(K+1)\) ordered edges of this type. Since an edge contributes at most one to \(\sum_x o_x\) unless supported in both directions, these bounds give (I.1).

### Counting light pairs

There are \(O_K(m)\) incidences between opposite pairs of a four-cycle when both pairs are light. For a fixed root \(x\), make a simple graph on \(N(x)\) by joining \(a,b\) when \(c(a,b)\le K\) and they have a common neighbor \(y\ne x\) with \(c(x,y)\le K\). Mark each edge with one such \(y\). At any tip there are at most \(K\) edges with a given mark, since all endpoints of edges marked \(y\) lie in \(N(x)\cap N(y)\). If a subgraph has minimum degree at least \(10K\), we can greedily build a three-edge path whose tips and marks are all distinct: when extending, discard tips already used or used as marks, and discard edges with a mark already used as a tip or mark. At most five vertices have been used before any extension, and excluding any one consumes at most \(K+1\) choices. An edge's mark cannot equal either of its endpoints. Such a path yields \(F\), a contradiction. Thus this simple graph has at most \(10K d(x)\) edges. For each such edge there are at most \(K\) possible witnesses \(y\), by \(c(a,b)\le K\). Summing over \(x\) proves the incidence bound.

Call a light pair exceptional if it lies in one of those four-cycles as an opposite pair. Its total codegree contribution, summed over exceptional pairs, is \(O_K(m)\). The sum over heavy pairs is \(O(m)\) by the bound on \(T_x\). For any other pair \(\{a,b\}\) of codegree \(c(a,b)\ge2\), all pairs of its common neighbors are heavy. The common neighbors form a clique in \(B_a\), so \(c(a,b)\le3\). Further, for every common neighbor \(v\) we have \(a,b\in U_v\), since some other common neighbor \(w\) forms a heavy pair with \(v\). Using baseline one for every pair and \(c-1\le 2c/3\) for \(c\in\{2,3\}\) gives
\[
\sum_v\binom{d(v)}2=\sum_{\{a,b\}}c(a,b)
\le \binom n2+\frac23\sum_v\binom{o_v}2+O_K(m).
\]

Put \(t=1/\sqrt3\). Because \(0\le o_v\le d(v)\),
\[
d(v)^2-\tfrac23 o_v^2
\ge\bigl(d(v)-(1-t)o_v\bigr)^2.
\]
After summing, the codegree bound gives an upper bound of \(n^2+O_K(m)\) on the left. For \(K\) large enough, Cauchy's inequality and (I.1) give a lower bound on the sum of the squares on the right of
\[
\left(1+t-\frac{62(1-t)}{K+1}\right)^2\frac{m^2}{n}.
\]
Thus \(m=O_K(n^{3/2})\) for fixed large \(K\). Taking the limit superior in \(n\) first and then letting \(K\) tend to infinity gives the claimed coefficient. \(\square\)

## Theorem J. The eleven-to-twelve step on eight vertices

\[
f(n;8,11)=\left(\frac1{\sqrt2}+o(1)\right)n^{3/2},
\qquad
f(n;8,12)\ge\left(\frac{47}{14\sqrt{21}}-o(1)\right)n^{3/2}.
\]
Since \(47/(14\sqrt{21})>1/\sqrt2\), this proves the strict comparison for all sufficiently large \(n\).

### An upper bound for a family of bipartite patterns

For integers \(t,r\ge2\), define \(H_{t,r}\) with row vertices \(x,w_1,\dots,w_t\) and column vertices \(v\) and \(tr\) leaves, \(r\) assigned to each \(w_i\). Add all edges from \(x\) to the columns, all edges from \(v\) to the rows, and all edges from each \(w_i\) to its assigned leaves. Then for fixed \(t,r\),
\[
\operatorname{ex}(n;H_{t,r})
\le \frac{\sqrt{L}}2 n^{3/2}+O_{t,r}(n),
\qquad
L=\begin{cases}
t+r-2 &\text{if both \(t,r\) are even},\\
t+r-1 &\text{otherwise}.
\end{cases}
\tag{J.1}
\]
The leading coefficient is sharp for \(t=2\) and even \(r\), since \(H_{2,r}\) contains \(K_{2,r+1}\). In particular, \(H_{2,2}\) has eight vertices, eleven edges, and coefficient \(1/\sqrt2\). Theorem H gives the same lower coefficient for \(f(n;8,11)\). Deleting one degree-two column other than \(v\) from \(H_{2,2}\) also gives a seven-vertex nine-edge pattern with upper coefficient \(1/\sqrt2\). Together with Theorem D this yields \(f(n;7,9)=(1/\sqrt2+o(1))n^{3/2}\).

**Proof of (J.1).** Let \(G\) be \(H_{t,r}\)-free with \(m\) edges and fix \(K=(t+1)(r+1)\). A pair is heavy if its codegree exceeds \(K\). For each \(x\), each tip \(v\in N(x)\) belongs to \(N(x)\cap N(w)\) for at most \(t-1\) heavy pairs \(\{x,w\}\). If there were \(t\) such centers \(w\), choose \(r\) of their common neighbors with \(x\) for each center, avoiding \(v\), every center and the previously chosen leaves. The threshold \(K\) makes these choices possible, producing \(H_{t,r}\) with anchors \(x,v\). Consequently
\[
\sum_{\{x,w\}\ \mathrm{heavy}}c(x,w)
\le \tfrac{t-1}{2}\sum_x d(x)=(t-1)m.
\tag{J.2}
\]

Fix an ordered edge \((x,v)\). For each \(w\in N(v)\setminus\{x\}\) with \(c(x,w)\ge r+1\), consider every star given by \(w\) and \(r\) leaves in \(N(x)\cap N(w)\setminus\{v\}\). A vertex-disjoint family of \(t\) such stars gives \(H_{t,r}\). Pick a maximal vertex-disjoint family and let \(A\) be its union. Then \(|A|\le (t-1)(r+1)\) and every eligible star meets \(A\).

Call the ordered path \(x,v,w\) exceptional for this ordered edge if \(w\in A\), or if \(w\) is adjacent to some \(z\in A\) with \(c(v,z)\le K\). Each \(z\) in the latter condition contributes at most \(K\) such \(w\), so over all ordered edges the number of exceptional paths is \(O_{t,r}(m)\). Consider any other path \(x,v,w\) with \(q=c(x,w)\ge r+1\). Among the \(q-1\) common neighbors of \(x,w\) other than \(v\), at most \(r-1\) lie outside \(A\); otherwise a star at \(w\) avoids \(A\). Each one in \(A\) forms a heavy pair with \(v\) by the definition of an exceptional path. Thus \(v\) has at least \(q-r\) heavy neighbors in \(N(x)\cap N(w)\).

If a pair \(\{x,w\}\) with \(q\ge r+1\) has no exceptional path starting at \(x\), the graph of heavy pairs on its common neighbors has minimum degree at least \(q-r\). It has maximum degree at most \(t-1\), since \(x\) belongs to the common neighborhood of every heavy pair in that graph. Hence \(q\le t+r-1\). If equality holds, the heavy-pair graph is \((t-1)\)-regular on \(t+r-1\) vertices. When both \(t\) and \(r\) are even this is impossible by the degree-sum identity. This proves that every pair of codegree exceeding \(L\) has an exceptional path. Such pairs that are light contribute only \(O_{t,r}(m)\) to the total codegree, since there are \(O_{t,r}(m)\) exceptional paths and light codegrees are bounded by \(K\). Heavy pairs contribute \(O_{t,r}(m)\) by (J.2). It follows that
\[
\frac{2m^2}{n}-m\le \sum_{\{x,w\}} c(x,w)
\le L\binom n2+O_{t,r}(m).
\]
Solving the quadratic proves (J.1). \(\square\)

### The twelve-edge lower bound

Each bipartite pattern on eight vertices and twelve edges either contains \(K_{2,4}\), \(K_{3,3}\) or \(J_{\mathrm{dis}}\), or is the cube \(Q_3\). Here is a direct classification.

- If the parts have sizes \(2,6\), the graph is \(K_{2,6}\).
- In parts of sizes \(3,5\), there are three missing positions. To avoid \(K_{2,4}\), the union of the missing positions in any two rows must use at least two columns. There cannot be a full row, since the other two would then each require at least two holes. The three rows therefore each miss one column, with distinct missing columns. Excluding the column missed by the first row gives \(J_{\mathrm{dis}}\).
- In parts of sizes \(4,4\), there are four missing positions. Two full rows give \(K_{2,4}\). With exactly one full row, the other three row hole counts are \(1,1,2\). If the two single holes are in distinct columns, those two rows and the full row give \(J_{\mathrm{dis}}\). If they are in the same column, they give \(K_{3,3}\). The same argument applies after transposing if there is a full column. With neither a full row nor a full column, the holes form a perfect matching and the pattern is \(Q_3\).

The \(K_{2,4}\) and \(J_{\mathrm{dis}}\) lower coefficients are \(\sqrt3/2\) by Füredi's theorem and Theorem G. The \(K_{3,3}\) and nonbipartite cases give larger exponents. For \(Q_3\), use the [construction in *A lower-bound construction for the cube*, Theorem 3](https://hexagonmath.org/pdf/2612.00032v1). The particular choice there with one third of the vertices tripled gives coefficient \(47/(14\sqrt{21})\) at all sufficiently large orders. This is smaller than \(\sqrt3/2\), giving the stated uniform lower bound.

## Theorem K. A larger lower coefficient for the thirteen-edge pattern

For \(H=K_{4,4}-M_3\),
\[
f(n;8,13)=\operatorname{ex}(n;H)
\ge\left(\frac{\sqrt3}{2}\cdot
\frac{47/36}{(7/6)^{3/2}}-o(1)\right)n^{3/2}.
\]
The coefficient is about \(0.897\), strictly above \(\sqrt3/2\). This is an explicit construction. The random-process lower bound in Theorem H is asymptotically larger and settles the strict comparison.

**Proof.** Use as a base the projective quotient from Theorem G, with possible isolated vertices added to reach the desired order. In addition to being \(K_{2,4}\)-free it has the following property from the concurrence argument: if distinct \(A,B,C\) share two common neighbors \(P,Q\), any third common neighbor of \(A,B\) and any third common neighbor of \(A,C\) must be equal. This holds even when one of the putative third neighbors is another row vertex. In the proof of Theorem G, the representation of the two third neighbors as intersections of concurrent lines only uses that the rows are distinct and that \(P,Q\) are adjacent to all three.

Choose some vertices of the base to double, leaving the others as singletons. Replace an edge with all possible edges between its fibers if at least one fiber is a singleton. Between two doubled fibers use a two-edge star, in either orientation. There are no edges within a fiber. Suppose the resulting graph contains \(H\), with its two sides called rows and columns. Two rows projecting to the same base vertex, together with two columns projecting to the same base vertex, would require a matching of size two in a two-by-two fiber block: each row and column misses at most one position, and the missing positions are disjoint. That is impossible in a star, and also impossible if the two fibers coincide. Thus one of the sides, say the columns, projects injectively.

If any two rows are merged in the projection, their projected row is full, since their missing positions were different or one of them already was full. Two projected full rows would give \(K_{2,4}\), so there cannot be two merges. A single merge must involve the original full row, again to avoid two projected full rows. With a single such merge, the projected rows are a full row and two rows each missing a different column. With no merges, select the full row and any two deficient rows to get the same pattern. In either case the common columns and the two differing third columns contradict the base's concurrence property. This argument permits coincidences between a deficient row and its missed column. Hence the doubled graph is \(H\)-free.

For \(N\) base vertices, double a uniformly random set of \(\lfloor pN\rfloor\) vertices. Relative to one edge of the base, the three possibilities contribute one, two, or two edges, according as zero, one, or both ends are doubled. The expected multiplier is \(1+2p-p^2+o(1)\). The order is \((1+p)N+O(1)\), and a choice of doubled vertices achieves at least the expected edge count. Set \(p=1/6\), take \(N=\lfloor 6n/7\rfloor\), and pad the resulting graph by isolated vertices to reach \(n\). Theorem H then gives the asserted lower bound on \(f(n;8,13)\). \(\square\)

## Theorem L. Smaller upper bounds at twelve and fourteen edges

\[
 f(n;8,12)\le \frac{\sqrt{14}}4 n^{3/2}+O(n),
 \qquad
 f(n;8,14)\le \left(\frac{\sqrt[3]2}{2}+o(1)\right)n^{5/3}.
\]
The leading upper coefficients are approximately \(0.9354\) and \(0.6300\), respectively. Theorem M improves the latter further. The \(12\to13\) comparison follows from Theorem H, and the comparison \(14\to15\) remains open here.

### Twelve edges

Use \(F=K_{4,4}-E(K_{2,2})\). In an \(F\)-free graph \(G\) with \(m\) edges, write \(c(u,v)=|N(u)\cap N(v)|\) and let \(s_j\) be the number of unordered pairs of codegree \(j\). A heavy pair is one of codegree at least four. For each heavy pair \(\{x,y\}\), send an incidence to each pair \(\{a,b\}\subset N(x)\cap N(y)\). We first show that only \(O(m)\) incidences are sent from one heavy pair to another.

Consider such an incidence, with both opposite pairs heavy. Put
\[
S=(N(x)\cap N(y))\setminus\{a,b\},\qquad
T=(N(a)\cap N(b))\setminus\{x,y\}.
\]
Both sets have size at least two. If \(|S\cup T|\ge4\), two disjoint two-element sets, one in \(S\) and one in \(T\), extend the original four-cycle to \(F\). This choice follows from Hall's theorem, using two slots with allowed set \(S\) and two with allowed set \(T\). Thus \(S\cap T\ne\varnothing\). In particular any opposite pair of codegree at least six sending to a heavy pair would force \(F\).

Take \(z\in S\cap T\). The four-cycle on \(x,a,y,b\) lies in \(G[N(z)]\), and all four vertices of the cycle have degree at most five in that neighborhood. For example, if \(x\) has at least six neighbors there, \(\{x,z\}\) has codegree at least six and sends to the heavy pair \(\{a,b\}\), a contradiction. The same argument applies to the other vertices. In the subgraph of \(G[N(z)]\) induced by its vertices of degree at most five there are \(O(d(z))\) four-cycles, by the degree bound. With \(z\) fixed, each such cycle accounts for at most two directed incidences. Summing over \(z\) proves the \(O(m)\) bound.

Consequently
\[
\sum_{\{x,y\}:\,c(x,y)\ge4}\binom{c(x,y)}2
\le s_2+3s_3+O(m).
\]
A pair of codegree two or three receives at most one or three incidences, respectively, since its common neighbors identify all possible sending pairs. For integers \(c\ge4\),
\[
c-\tfrac72\le\tfrac16\binom c2
\]
because the difference after multiplying by twelve is \((c-6)(c-7)\). At codegree two or three, the deficits from \(7/2\) are at least \(1/6\) and \(3/6\), respectively. Thus
\[
\frac{2m^2}{n}-m\le\sum_{\{u,v\}} c(u,v)\le\tfrac72\binom n2+O(m).
\]
Solving the quadratic gives \(\operatorname{ex}(n;F)\le(\sqrt{14}/4)n^{3/2}+O(n)\).

### Fourteen edges and a more general neighborhood bound

For fixed integers \(t\ge s\ge3\), let \(L_{s,t}\) be \(K_{s,t}\) with one extra vertex on the \(s\)-vertex side joined to two vertices on the other side. Then
\[
\operatorname{ex}(n;L_{s,t})
\le\left(\frac{(t-2)^{1/s}}2+o(1)\right)n^{2-1/s}.
\tag{L.1}
\]
In particular \(L_{3,4}\) is an eight-vertex fourteen-edge pattern. Also \(L_{3,3}=K_{3,4}-e\), so the Brown lower bound for \(K_{3,3}\) shows that \(\operatorname{ex}(n;K_{3,4}-e)=(1/2+o(1))n^{5/3}\). Since \(K_{3,4}-e\) is the only bipartite pattern on seven vertices with eleven edges, this gives \(f(n;7,11)\) to first order.

To prove (L.1), let \(G\) be \(L_{s,t}\)-free. For each \(x\) let \(A=N(x)\) and \(B=V(G)\setminus(A\cup\{x\})\). In the bipartite graph between \(A\) and \(B\), discard vertices in \(B\) with at most \(s\) neighbors in \(A\). The remaining graph contains no complete bipartite graph on \(s\) vertices \(T\subset A\) and \(t-1\) vertices \(W\subset B\). Indeed \(T\) and \(W\cup\{x\}\) would give \(K_{s,t}\). Each \(y\in W\) would have a neighbor \(a\in A\setminus T\), and that \(a\) would be adjacent to \(x\) and \(y\), giving \(L_{s,t}\). Therefore in the retained cross graph every \(s\)-subset of \(A\) has at most \(t-2\) common neighbors. Counting such subsets through their neighbors in \(B\), followed by the usual convexity bound, gives
\[
e(A,B)\le (t-2)^{1/s}d(x)n^{1-1/s}+O_s(n).
\]
The error includes the discarded cross edges. To see the convexity bound directly, for every nonnegative integer \(b\) one has \(s!\binom bs\ge (b-s+1)_+^s\). Sum this over the retained degrees and use the upper bound \((t-2)\binom{d(x)}s\) on their binomial sum.

The graph on \(A\) is \(K_{s,t}\)-free, since such a copy together with \(x\) gives \(L_{s,t}\). Hence \(e(G[A])=O_{s,t}(d(x)^{2-1/s})\). Let \(X=\sum_x d(x)^2\). Summing \(d(x)+2e(G[A])+e(A,B)=\sum_{a\in N(x)}d(a)\) over \(x\) gives
\[
X\le (t-2)^{1/s}n^{1-1/s}(2m)
O_{s,t}\bigl(n^2+n^{1/(2s)}X^{1-1/(2s)}\bigr).
\]
Here the bound on the sum of the internal link terms follows from Hölder's inequality. Using \(2m\le\sqrt{nX}\) first yields \(X=O_{s,t}(n^{3-2/s})\): if \(X\) exceeds a sufficiently large constant times this quantity, each term on the right is at most a fixed small fraction of \(X\). Substituting this bound shows that the error is \(o(n^{3-2/s})\) because \(s\ge3\). Now apply \(X\ge(2m)^2/n\) to obtain (L.1). \(\square\)

## Theorem M. A stronger upper coefficient at fourteen edges

Let \(D\) be the domino and let \(F=K_{4,4}-M_2\), where \(M_2\) is a two-edge matching. Then
\[
 f(n;8,14)\le\operatorname{ex}(n;F)
 \le \left(\frac12\left(\frac{2}{1+1/\sqrt2}\right)^{2/3}+o(1)\right)n^{5/3}.
\]
The leading upper coefficient is about \(0.556\). The graph \(F\) is obtained from \(D=K_{3,3}-M_2\) by adding one full row and one full column.

### Bipartite domino bound

For a bipartite \(D\)-free graph with parts \(A,B\) of sizes \(a,b\) and \(e\) edges, we claim
\[
(1+1/\sqrt2)e\le
a\sqrt b+b\sqrt a+O\!\left(\sqrt{(a+b)e}\right).
\tag{M.1}
\]
Call a pair in one part heavy if its codegree is at least three. At a vertex \(v\), let \(o_v\) count the union of the common neighborhoods of \(v\) and its heavy partners. These common neighborhoods are pairwise disjoint for fixed \(v\). If two intersect at a vertex \(u\), select a distinct second common neighbor from each, giving two four-cycles forming a domino at the edge \(uv\). Also an edge \(uv\) cannot be counted in both \(o_u\) and \(o_v\). If there are heavy pairs \(\{u,w\}\) and \(\{v,z\}\) with \(v\in N(u,w)\), \(u\in N(v,z)\), choose a second tip for each from the appropriate common neighborhood, avoiding \(z\) and \(w\), respectively. The two four-cycles again form a domino. These choices exist since the pairs have codegree at least three and the bipartition separates the remaining vertices. In particular \(\sum_v o_v\le e\).

Consider pairs in \(A\). Heavy pairs contribute \(O(e)\) to the sum of codegrees, by disjointness of their common neighborhoods at each endpoint. A pair of codegree two for which the opposite pair is also of codegree two gives a four-cycle with no other four-cycle sharing an edge. Any such other cycle would either give a domino or increase one of the two codegrees. Thus there are \(O(e)\) such pairs. For all other pairs of codegree two, both endpoints are counted in \(o_v\) at each of their two common neighbors \(v\in B\), because those neighbors form a heavy pair. It follows that
\[
\sum_{v\in B}d(v)^2-\frac12\sum_{v\in B}o_v^2\le a^2+O(e).
\]
There is a corresponding bound with \(A,B\) reversed. Let \(t=1/\sqrt2\). The left side for \(B\) is at least \(\sum_{v\in B}(d(v)-(1-t)o_v)^2\), since \(0\le o_v\le d(v)\). Cauchy's inequality now gives
\[
e-(1-t)\sum_{v\in B}o_v\le a\sqrt b+O(\sqrt{be}).
\]
Adding the bounds for both sides and using \(\sum_v o_v\le e\) proves (M.1).

### Applying the bound to the two full vertices

Let \(G\) be \(F\)-free with adjacency matrix \(A_G\), \(m\) edges, degree vector \(\mathbf d\), and \(X=\sum_v d(v)^2\). Write \(T=\operatorname{tr}(A_G^4)\). For each edge \(uv\), form the bipartite cross graph \(L_{uv}\) with disjoint sides \(N(u)\setminus(N(v)\cup\{v\})\) and \(N(v)\setminus(N(u)\cup\{u\})\), taking the existing edges between these sides. Each \(L_{uv}\) is domino-free, as any domino in it together with \(u,v\) gives \(F\).

Let \(C_4(G)\) be the number of four-cycles. Counting them at their edges gives
\[
4 C_4(G)-O(X)\le \sum_{uv\in E(G)} e(L_{uv})\le 4 C_4(G).
\tag{M.2}
\]
Indeed a four-cycle at a given edge is lost from its cross graph only if there is a chord from a root to the other root's remaining neighbor on the cycle. Such a cycle has two triangles sharing an edge, so the number of losses is at most a constant times \(\sum_{uv\in E(G)}c(u,v)^2\). For each \(v\), the graph \(G[N(v)]\) is \(J_{\mathrm{dis}}\)-free, since adding \(v\) as a full row to that pattern gives \(F\). Theorem F's codegree inequality shows that the sum of squared degrees in \(G[N(v)]\) is \(O(d(v)^2)\). These neighborhood degrees are the \(c(u,v)\) over \(u\in N(v)\), which proves the error bound in (M.2). Also \(T=8C_4(G)+2X-2m\).

The sum of the main terms in (M.1) is at most
\[
S=\sum_{u,v} (A_G)_{uv}\,d(u)\sqrt{d(v)}
\le \sqrt{(\mathbf d^{\mathsf T}A_G\mathbf d)\,X}
\le T^{1/8}X\le nT^{5/8}.
\]
The first inequality is Cauchy applied over ordered edges. The second uses \(\|A_G\|\le T^{1/4}\), and the last uses \(X=\|A_G\mathbf 1\|^2\le n T^{1/2}\). The error terms in (M.1) sum to \(O(\sqrt{XT})\) by Cauchy and (M.2). Combining the bounds yields
\[
\frac T2\le \frac{nT^{5/8}}{1+1/\sqrt2}
+O\!\left(n T^{1/2}+\sqrt n\,T^{3/4}\right).
\]
Along any sequence where \(T\ge\varepsilon n^{8/3}\) for a fixed \(\varepsilon>0\), the errors are \(o(T)\). Thus \(T^{3/8}\le(2/(1+1/\sqrt2)+o(1))n\). Along any sequence where \(T=o(n^{8/3})\), the average degree is at most \(T^{1/4}=o(n^{2/3})\). In either case, using \(2m/n\le T^{1/4}\) gives the asserted upper coefficient. \(\square\)

## Corollary N. The first nine-vertex comparison

For sufficiently large \(n\), \(f(n;9,10)<f(n;9,11)\). Theorem A bounds \(f(n;9,10)\) by \(O(n^{4/3})\). Every bipartite eleven-edge pattern on nine vertices contains a \(C_4\). In fact, for the possible part sizes \(2+7,3+6,4+5\), counting pairs of neighbors on the smaller side over vertices of the larger side gives at least \(4,5,7\), respectively. These are the minima when degrees on the larger side sum to eleven and differ by at most one. They exceed the respective numbers \(1,3,6\) of pairs on the smaller side. Thus each pattern contains \(C_4\), or is nonbipartite, and \(f(n;9,11)=\Omega(n^{3/2})\).

## Theorem O. Turán bounds for two stars joined across an edge

Let \(R_{r,s}\) be the pattern \(H_{2,r}\) of Theorem J with \(s\) leaves in the second star instead of \(r\), where \(2\le r\le s\) are fixed. Then
\[
\begin{aligned}
\operatorname{ex}(n;R_{r,s})&=(\sqrt{s}/2+o(1))n^{3/2} &&(r<s),\\
\operatorname{ex}(n;R_{r,r})&\le \tfrac12\sqrt{r+r/(2r+1)}\,n^{3/2}+O_r(n)
&& (r\text{ odd}).
\end{aligned}
\]
The first result yields \(f(n;9,13)\le(\sqrt3/2+o(1))n^{3/2}\), by using \(R_{2,3}\). For even \(r=s\), Theorem J already gives the sharp coefficient \(\sqrt r/2\).

**Unequal stars.** In an \(R_{r,s}\)-free graph, take a pair to be heavy if its codegree is greater than \(K=2(r+s+4)\). Each root \(x\) and tip \(v\in N(x)\) have at most one heavy partner \(w\) of \(x\) adjacent to \(v\), since two such partners admit disjoint \(r\)- and \(s\)-leaf stars. Thus the sum of heavy codegrees is \(O(m)\), as in (J.2).

At an ordered edge \((x,v)\), whenever there is an \(s\)-leaf star with center \(w\in N(v)\setminus\{x\}\) and leaves in \(N(x)\cap N(w)\setminus\{v\}\), fix one and call its vertex set \(A\). Any \(r\)-leaf star of the same form meets \(A\). There are only \(O_{r,s}(1)\) choices of \(w\in N(v)\setminus\{x\}\) for which \(w\in A\), or \(w\) is adjacent to a vertex \(z\in A\) with \(c(v,z)\le K\). Call these ordered paths \(x,v,w\) exceptional. This gives \(O_{r,s}(m)\) exceptional paths in total.

If \(q=c(x,w)\ge s+1\), the chosen \(s\)-leaf star exists at each ordered edge \((x,v)\) with \(v\in N(x)\cap N(w)\). For a nonexceptional path, at most \(r-1\) of the \(q-1\) common neighbors other than \(v\) lie outside \(A\), as otherwise an \(r\)-leaf star at \(w\) avoids \(A\). Hence \(v\) has at least \(q-r\) heavy partners within \(N(x)\cap N(w)\). Each is adjacent to \(x\), so there is at most one. Since \(q-r\ge2\), all such paths are exceptional. Light pairs of codegree greater than \(s\) then contribute \(O_{r,s}(m)\). With the heavy-pair bound, \(\sum c(x,w)\le s\binom n2+O_{r,s}(m)\). This yields the upper bound by Cauchy's inequality. The lower bound follows from \(K_{2,s+1}\subset R_{r,s}\).

**Equal odd stars.** Use the same choice of heavy threshold and exceptional paths, now with \(s=r\). A light pair of codegree greater than \(r+1\) has an exceptional path. A pair of codegree exactly \(r+1\) with no exceptional path has a perfect matching of heavy pairs on its common neighborhood \(S\): each vertex of \(S\) has at least one heavy partner there by the preceding argument, and at most one by the bound at \(x\). Pairs of codegree \(r+1\) with an exceptional path number \(O_r(m)\).

For such a matching on \(S=N(x)\cap N(w)\), consider a nonmatching pair \(\{v,b\}\subset S\) with \(c(v,b)\ge r+1\). Let \(z\) be the mate of \(v\). Then \(z\in N(v)\cap N(b)\). Otherwise, at the ordered edge \((v,x)\), choose the \(r\)-leaf star at \(b\) from its common neighbors with \(v\) other than \(x\), automatically avoiding \(z\). The heavy pair \(\{v,z\}\) can then supply a disjoint \(r\)-leaf star centered at \(z\), giving \(R_{r,r}\).

The incidence from \(\{x,w\}\) to \(\{v,b\}\) now gives the cycle \(x,v,w,b\) inside \(G[N(z)]\), with \(v\) having degree greater than \(K\) there. In that neighborhood graph two vertices of degree greater than \(K\) cannot share a neighbor \(u\). If they did, they would form the two centers of a tree with middle vertex \(u\) and \(r\) extra leaves at each center. Together with \(z\) as the full row this tree gives \(R_{r,r}\). So a cycle containing a high-degree vertex has a vertex of degree at most \(K\) opposite it. For each such opposite vertex, choose its two neighbors on the cycle. The first neighbor determines the high-degree vertex uniquely, since it has at most one high-degree neighbor. Thus there are \(O_r(d(z))\) of these cycles in \(G[N(z)]\), and each accounts for at most two directed incidences between its opposite pairs. Summing over \(z\) shows that only \(O_r(m)\) nonmatching incidences have recipient codegree at least \(r+1\).

Each sender of codegree \(r+1\) with no exceptional path has \((r+1)(r-1)/2\) nonmatching incidences. A recipient of codegree \(c\le r\) can receive at most \(\binom c2\), as its common neighbors identify all possible senders. Let \(\beta=r+r/(2r+1)\); the excess \(r+1-\beta\) per sender is the number of its nonmatching incidences times \(2/((2r+1)(r-1))\). The deficit \(\beta-c\) for \(c\le r\) is at least \(\binom c2\) times this same amount. Cancelling in the codegree sum and allowing the \(O_r(m)\) error gives \(\sum c(x,w)\le\beta\binom n2+O_r(m)\). The quadratic edge bound follows. \(\square\)

## Bounded-fiber constructions at the fifteen-edge target

Let \(G\) be a \(K_{4,4}\)-free graph whose vertices are partitioned into \(N\) fibers of size bounded by a fixed \(b\). Let \(B\) be the simple graph on these fibers with a cross edge whenever \(G\) has any edge between the two fibers. For \(j\ge1\), let \(V_j\) be the set of fibers of size at least \(j\). Then
\[
e(G)\le \sum_{j=1}^b e(B[V_j])+O_b(N^{3/2}).
\]
In particular, if \(B\) is \(K_{3,3}\)-free then \(e(G)\le(1/2+o(1))|V(G)|^{5/3}\). Thus fixed-size replacements of vertices of Brown's graph, even with arbitrary bipartite blocks replacing its edges, cannot improve the \(0.5\) lower coefficient at the fifteen-edge target.

Label the vertices inside each fiber in \(\{1,\dots,b\}\). Whenever a cross block has a vertex incident to at least two edges, it contributes an arc to a directed auxiliary graph of one of finitely many types \((i,j,\ell)\). The arc goes from the fiber containing the two neighbors of labels \(i,j\) to the fiber containing their common neighbor of label \(\ell\). Restrict each type to arcs directed from one part of a cut of the fibers to the other. A cut exists retaining at least a quarter of the arcs of that type, by averaging a random cut with labeled parts. Two vertices on the tail side having four common neighbors on the head side would give \(K_{4,4}\) in \(G\), by taking the prescribed pair from each of the two tail fibers. Hence each type has \(O_b(N^{3/2})\) arcs by the bipartite codegree count. The corresponding cross blocks and the edges inside fibers contribute at most \(O_b(N^{3/2})\) edges.

Every remaining block is a matching and contributes at most the size of its smaller fiber. Summing those sizes gives the displayed sum over \(j\). If \(B\) is \(K_{3,3}\)-free, the Brown–Füredi asymptotic bounds the sum by \(\tfrac12\sum_j |V_j|^{5/3}+o(N^{5/3})\). Finally \(\sum_j |V_j|=|V(G)|\) and \(\sum_j |V_j|^{5/3}\le(\sum_j |V_j|)^{5/3}\). These inequalities give the claimed bound.

## Nine vertices at fifteen through seventeen edges

There is a strict jump across these two steps jointly:
\[
f(n;9,15)=O(n^{8/5})=o(f(n;9,17)),\qquad f(n;9,17)=\Theta(n^{5/3}).
\]
Use a six-cycle with a pendant leaf as the starting graph in the Erdős–Simonovits construction \(K_{1,1}*L\) cited in Theorem H. By Lemma 1 and the six-cycle bound it has \(\operatorname{ex}(n;L)=O(n^{4/3})\). Its extension has nine vertices, fifteen edges, and Turán number \(O(n^{8/5})\).

At seventeen edges, the only possible bipartition sizes are \(3+6\) and \(4+5\). In the first case there is at most one missing edge, so the pattern contains \(K_{3,3}\). In the second case there are three holes. Remove a row covering at least one and then at most two columns covering the others. The remaining entries contain \(K_{3,3}\). This gives the Brown lower bound, and \(K_{3,6}-e\) gives the upper bound by Kővári–Sós–Turán.

At sixteen edges, the same argument leaves just one bipartite pattern without \(K_{3,3}\), namely \(K_{4,5}-M_4\) with a matching of four edges removed. Indeed, in sizes \(4+5\), if two of the four holes share a row, delete that row and at most two columns. If no holes share a row but two share a column, delete a row outside that column's holes, then cover the remaining three holes with at most two columns. A matching of four holes cannot be covered by one row and two columns. In sizes \(3+6\), the two holes leave at least four full columns. These facts identify the exceptional pattern. The individual comparisons are proved in the later sixteen-to-seventeen and fifteen-to-sixteen sections.

## Theorem P. The fourteen-edge upper coefficient can be lowered

Let \(F=K_{4,4}-M_2\) and \(c_*=\frac12(2/(1+1/\sqrt2))^{2/3}\), as in Theorem M. There is an absolute \(\varepsilon>0\) such that, for all sufficiently large \(n\),
\[
 f(n;8,14)\le\operatorname{ex}(n;F)\le(c_*-\varepsilon)n^{5/3}.
\]
The proof gives a strict improvement at the top of the interval of possible coefficients. It does not make the upper bound smaller than the known lower bound \(1/2\) for the remaining fifteen-edge pattern.

### A strict improvement for balanced domino-free bipartite graphs

Write \(t=1/\sqrt2\) and let \(D\) be the domino. There is a fixed \(\eta>0\) such that for all sufficiently large \(a,b\) with \(2/3\le a/b\le3/2\), a \(D\)-free bipartite graph with parts \(A,B\) of sizes \(a,b\) has at most
\[
\left(\frac{1}{1+t}-\eta\right)(a\sqrt b+b\sqrt a)
\tag{P.1}
\]
edges. Use the notation of the bipartite lemma in Theorem M. An edge counted in \(o_v\) is called supported from \(v\). Each edge is supported from at most one endpoint. At each vertex set \(u_v=d(v)-(1-t)o_v\). For the part \(A\) the codegree bound in Theorem M gives
\[
\sum_{v\in A}u_v^2+2(1-t)\sum_{v\in A}o_v(d(v)-o_v)\le b^2+O(e).
\tag{P.2}
\]
The first two terms on the left add up to \(\sum_{v\in A}(d(v)^2-o_v^2/2)\). There is a symmetric bound for \(B\).

If (P.1) failed for every \(\eta>0\), there would be a sequence with \(h=\max(a,b)\to\infty\) and \((1+t)e=a\sqrt b+b\sqrt a+o(h^{3/2})\). Here the upper direction of this asymptotic follows from (M.1), or from (P.2) and Cauchy. Since \(\sum_v o_v\le e\) and \(\sum_v u_v=2e-(1-t)\sum_v o_v\), Cauchy in (P.2) on each part gives
\[
 e-\sum_v o_v=o(h^{3/2}),\quad
 \sum_{v\in A}u_v=b\sqrt a+o(h^{3/2}),\quad
 \sum_{v\in B}u_v=a\sqrt b+o(h^{3/2}).
\]
Indeed each part sum is at most its respective main term plus \(o(h^{3/2})\), and the two part sums together are at least \((1+t)e\). Consequently the variances \(\sum_{v\in A}(u_v-\overline u_A)^2\) and \(\sum_{v\in B}(u_v-\overline u_B)^2\) are \(o(h^2)\), and (P.2) gives \(\sum_v o_v(d(v)-o_v)=o(h^2)\).

In each part label a vertex outgoing if \(o_v\ge d(v)/2\), and incoming otherwise. The total of \(\min(o_v,d(v)-o_v)\) over all vertices is \(o(h^{3/2})\), by Cauchy and the last bound. An edge joining two outgoing vertices is unsupported at one of them, and an edge joining two incoming vertices either is unsupported at both or is supported from an incoming endpoint. Thus edges with endpoints of the same label total \(o(h^{3/2})\).

The variances also imply that the sum of \(d(v)^2\) over vertices with \(d(v)>C\sqrt h\) is \(o(h^2)\) for a sufficiently large fixed \(C\): \(u_v\ge t\,d(v)\) and both part means are \(O(\sqrt h)\). A wedge with endpoints of distinct labels in \(A\) uses a same-label edge at its center in \(B\). The wedges centered at degree at most \(C\sqrt h\) thus total \(o(h^2)\), and the higher-degree centers contribute \(o(h^2)\) by the tail bound. This argument also applies with the parts interchanged.

In the codegree count proving (M.1), the baseline counts every pair in \(A\) once. Among pairs with distinct labels, all but \(o(h^2)\) have zero codegree by the wedge count. Thus one can subtract \(2|A_{\rm out}|\,|A_{\rm in}|\) from the right side \(a^2+O(e)\) of the squared-degree inequality on \(B\), up to an added \(o(h^2)\). The left side is already at least \(\sum_{v\in B}u_v^2=a^2+o(h^2)\). Therefore \(|A_{\rm out}|\,|A_{\rm in}|=o(h^2)\), and likewise in \(B\). Along a subsequence there is a dominant label in each part. Minority vertices meet only \(o(h^{3/2})\) edges, by Cauchy and \(\sum_v d(v)^2=O(h^2)\). Hence the two dominant labels must be opposite.

For instance, if \(A\) is mainly outgoing and \(B\) mainly incoming, \(\sum_{v\in B}o_v=o(h^{3/2})\) and \(\sum_{v\in A}o_v=e+o(h^{3/2})\). The two equations for the part sums give \(t e=b\sqrt a+o(h^{3/2})\) and \(e=a\sqrt b+o(h^{3/2})\). They imply \(b/a\to t^2=1/2\). Reversing the labels implies \(a/b\to1/2\), also excluded. This proves (P.1).

The excluded ratios \(2:1\) and \(1:2\) can attain (M.1) to first order. Start with the point-line incidence graph on two parts of size \(h=q^2+q+1\) in a projective plane of order \(q\), and double the vertices on one side. Every four-cycle uses both copies of one vertex, because the incidence graph is \(C_4\)-free. Two four-cycles sharing an edge therefore share at least three vertices, so the graph is domino-free. Its \((2+o(1))h^{3/2}\) edges attain the main term of (M.1) at \(a=2h,b=h\).

### Using the balanced improvement in cross neighborhoods

If Theorem P failed, Theorem M would give a sequence of \(F\)-free graphs with \(m/n^{5/3}\to c_*\). Use the notation \(T=\operatorname{tr}(A_G^4)\), \(X=\sum_v d(v)^2\), and \(\overline d=2m/n\). Theorem M gives \(T^{3/8}\le(2/(1+t)+o(1))n\) on this sequence, while \(T^{1/4}\ge\overline d\). Therefore \(\overline d/T^{1/4}\to1\) and \(X\le n\sqrt T=n\overline d^{\,2}+o(n^{7/3})\). In particular \(\sum_v(d(v)-\overline d)^2=o(n^{7/3})\).

All but \(o(m)\) edges have both endpoint degrees within \(0.1\overline d\) of \(\overline d\). The exceptional vertices are \(o(n)\) in number by the variance bound and meet \(o(m)\) edges by Cauchy. Also \(\sum_{uv\in E(G)}c(u,v)^2=O(X)\) from the proof of (M.2), so only \(o(m)\) edges have \(c(u,v)>0.05\overline d\). Thus on \(m-o(m)\) edges the disjoint cross neighborhoods \(L_{uv}\) have sides of sizes \(a,b=\Theta(n^{2/3})\) with \(2/3\le a/b\le3/2\). Apply (P.1) to these and the original (M.1) to the other edges. This saves \(\eta\sum (a\sqrt b+b\sqrt a)=\Omega(n^{8/3})\) over the right side of the summed bound in Theorem M, since each of the \(m-o(m)\) terms is \(\Theta(n)\). The error sum in that theorem is \(o(n^{8/3})\). We obtain
\[
\frac T2\le\frac{nT^{5/8}}{1+t}-\Omega(n^{8/3}).
\]
This contradicts \(T^{3/8}=(2/(1+t)+o(1))n\). \(\square\)

## An improved unconditional coefficient from the domino cut limit

For \(a,b\to\infty\) with \(a/b\) bounded away from zero and infinity, a domino-free bipartite graph on parts of sizes \(a,b\) satisfies
\[
 e\le (\sqrt{2/3}+o(1))\sqrt{ab(a+b)}.
\tag{DC.1}
\]
The coefficient \(\sqrt{2/3}\) can be decreased by a fixed positive amount if \(2/3\le a/b\le3/2\). As a consequence there is an absolute \(\epsilon>0\) such that
\[
 f(n;8,14)\le \operatorname{ex}(n;K_{4,4}-M_2)
 \le (6^{-1/3}-\epsilon)n^{5/3}
\]
for all sufficiently large \(n\).

### Weighted pair inequalities

Use the supports of Theorem M, so an edge can be supported from at most one endpoint. Let \(A,B\) be the two parts, \(W\) the adjacency, \(P\) the edges supported from \(A\), and \(Q\) the edges supported from \(B\), all viewed as matrices on \(A\times B\). For weights \(0\le s_i\le1\) of the vertices of \(A\), the weighted version of the pair count in (M.1) is
\[
 \sum_{j\in B}\left[\left(\sum_i s_i W_{ij}\right)^2-
        \frac12\left(\sum_i s_i Q_{ij}\right)^2\right]
 \le \left(\sum_i s_i\right)^2+O(e).
\tag{DC.2}
\]
Indeed, weight each pair of vertices of \(A\) by the product of their weights. The diagonal, heavy pairs and isolated squares give \(O(e)\) as in (M.1), because the weights are at most one. Each remaining pair with two witnesses has both edges supported from each witness, so the subtraction pays for its excess. Symmetrically use column weights and subtract half the squared \(P\)-degrees.

### Passing to kernels

Put \(h=\max(a,b)\) and represent the three matrices as step kernels on two unit intervals, giving equal measures to the vertices within each part and multiplying all matrix values by \(\sqrt h\). Consider any sequence in the given ratio range and pass to a subsequence so \(h/a\to\alpha\) and \(h/b\to\beta\). In this normalization (DC.2) gives, for each measurable row set \(S\),
\[
 \int_0^1\left[d_W(S,y)^2-\tfrac12 d_Q(S,y)^2\right]\,dy
 \le (h/b)|S|^2+o(1),\qquad
 d_W(S,y)=\int_S W(x,y)\,dx ,
\tag{DC.3}
\]
with an error uniform over \(S\), since \(e=O(h^{3/2})\). Likewise the column inequality uses \(h/a\) and \(P\).

The three kernels have a joint cut-convergent subsequence up to relabelings within the two parts. Here are the compactness details. Dropping the subtraction at the expense of a factor two in (DC.3) and applying Cauchy to the columns of each partition cell shows that all step averages along partitions of minimum cell measure at least any fixed \(\eta>0\) have \(L^2\) bounded by a constant independent of \(\eta\), for large enough \(h\). This also applies to \(P,Q\) by domination. One can view each kernel as symmetric on the union of two half-intervals by filling the transpose block and putting zeros within the parts. For partitions mixing the two parts, apply the squared-degree bound to each half of a cell, add the bounds and use Cauchy as before. Thus the kernels satisfy the upper-\(L^2\) hypothesis of the [Borgs–Chayes–Cohn–Zhao sparse weak regularity theorem](https://arxiv.org/abs/1401.2906).

For each fixed cut error tolerance, apply the theorem to each kernel and refine their three partitions with the partition into two parts. The resulting tuple of approximants has bounded values and a bounded number of steps. Such tuples are totally bounded up to common relabelings within the parts, by discretizing the step values and measures of the joint cells. This gives a joint cut-Cauchy subsequence with consistent relabelings. The limiting averages on fixed dyadic partitions of the two intervals form \(L^2\)-bounded martingales, giving three limit kernels in \(L^2\). The cut-Cauchy property identifies these kernels with the cut limits: first check rectangle integrals on dyadic rectangles and then approximate each measurable rectangle by such rectangles, using the uniform cut-Cauchy bound against a fixed integrable member of the subsequence. In particular, \(P,Q\ge0\) and \(P+Q\le W\) in the limit.

For each fixed dyadic row set \(S\), the cut limits give \(L^1\) convergence of the functions \(d_W(S,\cdot)\) and \(d_Q(S,\cdot)\), hence almost-everywhere convergence along a further subsequence. Fatou's lemma in (DC.3) gives the inequality with \(\beta\), since the integrand is nonnegative. This also holds for the whole interval, and similarly for columns with \(\alpha\). Divide by \(|S|^2\) and shrink dyadic intervals to a row point, applying differentiation and Fatou once more. We obtain the pointwise bounds
\[
 \int_0^1(W(x,y)^2-Q(x,y)^2/2)\,dy\le\beta,\qquad
 \int_0^1(W(x,y)^2-P(x,y)^2/2)\,dx\le\alpha .
\]
Add their integrals and use \(P^2+Q^2\le W^2\). It follows that \((\int W)^2\le\int W^2\le 2(\alpha+\beta)/3\). Undoing the normalization proves (DC.1).

If equality holds for a limiting ratio strictly between \(1/2\) and \(2\), \(W\) is a positive constant \(w\), \(P+Q=w\), and \(PQ=0\). Both pointwise inequalities must be equalities almost everywhere. Thus the squared norm of a row of \(Q\) is \(2(w^2-\beta)\), and the squared norm of a column of \(P\) is \(2(w^2-\alpha)\). Applying (DC.3) to the whole interval gives a lower bound \(2(w^2-\beta)\) for the squared norm of the average row of \(Q\). Equality in Jensen forces all its rows to agree. Similarly all columns of \(P\) agree. The identity \(P+Q=w\) then makes both kernels constant, whereas \(PQ=0\) and the two positive squared norms forbid this. The same compactness argument on the ratio interval \([2/3,3/2]\) yields a uniform strict improvement.

### Summing the link bounds

Outside the ratio interval \([1/2,2]\), the main term of (M.1) is at most the main term of (DC.1), as follows by squaring their ratio. Within the interval, (DC.1) applies with a uniform \(o(1)\), and bounded part sizes can be covered by a constant error. For the cross graphs \(L_{uv}\) of Theorem M, with the notation \(T,X,\mathbf d\) used there, the sum of the new main terms is at most
\[
 \sqrt{\frac23}\sum_{uv\in E(G)}\!\sqrt{d(u)d(v)(d(u)+d(v))}
 \le \sqrt{\frac{\mathbf d^{\mathsf T}A_G\mathbf d\,X}{3}}
 \le \frac{nT^{5/8}}{\sqrt3}.
\]
The first inequality uses Cauchy and \(\sum_{uv\in E(G)}(d(u)+d(v))=X\). The errors from (M.1) and bounded sizes are lower order as in Theorem M, and the remaining uniform \(o(1)\) term sums to \(o(nT^{5/8})\). Combining with (M.2) gives the unconditional limiting coefficient \(6^{-1/3}\). If a sequence attained that coefficient, the same argument as at the end of Theorem P would give degree variance \(o(n^{7/3})\). All but \(o(e(G))\) links would then have side ratios in \([2/3,3/2]\) and both sizes of order \(n^{2/3}\), using the same bound on adjacent pair codegrees. The strict improvement in (DC.1) saves \(\Omega(n^{8/3})\) across these links, excluding equality in the limiting coefficient. \(\square\)

### An explicit bound from the imbalance of the two sides

The same cut-limit inequalities give
\[
\limsup_{n\to\infty}\frac{\operatorname{ex}(n;K_{4,4}-M_2)}{n^{5/3}}
\le \frac12 A_0^{2/3}\exp\!\left(\frac{2B_0^2}{9A_0^2}\right)
<0.545258,\qquad
A_0=\frac{2+\sqrt2}{3},\quad B_0=2\sqrt3-2-\sqrt2.
\tag{DC.4}
\]
In the bipartite cut limit, add any unsupported mass \(W-P-Q\) to \(P\), which preserves the inequalities. Write \(t=1/\sqrt2\), \(d(x)=\int W(x,y)\,dy\) and \(p(x)=\int P(x,y)\,dy\). The row bound on the squared kernel implies
\[
 t d(x)+(1-t)p(x)\le\sqrt\beta ,
\]
because \(W^2-Q^2/2\ge (P+tQ)^2\) and by Cauchy. In particular \(d(x)\le\sqrt{2\beta}\). Put \(s=d(x)/\sqrt\beta\). Since \(p\le d\) and \(p\le(\sqrt\beta-td)/(1-t)\), we have
\[
 \frac{d(x)^2-p(x)^2/2}{\beta}\ \ge\
 \phi(s),\qquad
 \phi(s)=
 \begin{cases}
 s^2/2,&0\le s\le1,\\[2pt]
 1/2+\dfrac{3(s-1)}{2(\sqrt2-1)},&1\le s\le\sqrt2 .
 \end{cases}
\]
In the second interval, the quadratic lower bound obtained by taking the maximum permitted \(p\) is concave and lies above its chord, which is the displayed line. The column version of (DC.3) on the whole interval gives \(\int(d^2-p^2/2)\le\alpha\). Jensen with the convex function \(\phi\) bounds \(\int W=\int d\). For \(a\ge b\ge a/2\), so \(1/2\le\alpha/\beta\le1\), it gives
\[
 e\le a\sqrt b\,\left[1+c\left(\frac ba-\frac12\right)\right]
       +o\bigl(a\sqrt b+b\sqrt a\bigr),
 \qquad c=\frac{2(\sqrt2-1)}3 .
\]
Dividing the main term by \(g=\sqrt{ab(a+b)}\) and putting \(z=|a-b|/(a+b)\) yields
\[
 \frac{A_0+(2-\sqrt2)z}{\sqrt{2(1+z)}} .
\]
This is convex on \(0\le z\le1/3\), by differentiating twice. The endpoints are \(A_0/\sqrt2\) and \(\sqrt{2/3}\). Hence an upper bound for the ratio is \((A_0+B_0 z)/\sqrt2\) in this interval. Outside it, (M.1) has main term at most \(\sqrt{2/3}\,g\), which also lies below the displayed affine bound on the ratio.

When summing the links at edges \(uv\) of \(G\), their sizes equal \(d(u),d(v)\) minus the same quantity \(1+c(u,v)\). Both \(g\) and the factor \(\sqrt{ab/(a+b)}\) of \(|a-b|\) in \(zg\) can be upper bounded using the original degrees. Moreover, if \(\overline d=2e(G)/n\), then
\[
 \sum_{uv\in E(G)}\frac{(d(u)-d(v))^2}{d(u)+d(v)}
 \le \sum_v (d(v)-\overline d)^2=X-n\overline d^{\,2}.
\]
This follows by applying Cauchy to the difference of \(d(u)-\overline d\) and \(d(v)-\overline d\), with denominators \(d(u),d(v)\), and summing over edges. A second Cauchy bound on the \(zg\) terms, together with the bound on the \(g\) terms and (M.2), gives
\[
 \frac T2\le \frac12 \sqrt{\mathbf d^{\mathsf T}A_G\mathbf d}\,
       \bigl(A_0\sqrt X+B_0\sqrt{X-n\overline d^{\,2}}\bigr)+o(T).
\]
As before it suffices to use sequences with \(T\) bounded below by a positive constant times \(n^{8/3}\); the errors are lower order there. Define \(u=\sqrt{1-\overline d^{\,2}/\sqrt T}\). Using \(X\le n\sqrt T\) and \(\mathbf d^{\mathsf T}A_G\mathbf d\le T^{1/4}X\) yields
\[
 \frac{\overline d}{n^{2/3}}\le
 \sqrt{1-u^2}(A_0+B_0u)^{2/3}+o(1)
 \le A_0^{2/3}\exp\!\left(\frac{2B_0^2}{9A_0^2}\right)+o(1).
\]
The last inequality follows from \(\tfrac12\log(1-u^2)\le -u^2/2\), \(\log(1+B_0u/A_0)\le B_0u/A_0\), and the maximum of the resulting quadratic. This proves (DC.4). \(\square\)

## A saturation obstruction for the final eight-vertex step

There are arbitrarily large \(K_{4,4}-M_2\)-free graphs for which adding any missing edge creates \(K_{4,4}-e\). To see this, take a common two-vertex clique and join it to each of \(m\) vertex-disjoint five-vertex cliques. The two patterns are 3-vertex-connected. Deleting any two vertices leaves either a \(3+3\) bipartition with minimum degree two, or a \(2+4\) bipartition in which the two vertices on the smaller side have a common neighbor and the four on the larger side each have a neighbor. The remaining graph is connected in both cases. Hence any copy would lie within one seven-vertex block, which is too small.

The only missing edges join two different five-vertex blocks. After adding \(xy\) between different blocks, place \(x\) as the deficient row, with the two common-clique vertices and \(y\) as its three adjacent columns. Use the remaining four vertices of \(y\)'s block as the other three rows and the column missed by \(x\). This creates \(K_{4,4}-e\). The example has only \(O(n)\) edges, so it rules out an unrestricted one-edge saturation argument and leaves the extremal-density version open.

### Augmentation at three vertices with identical neighborhoods

Let \(G\) be \(K_{4,4}-M_2\)-free. If three distinct vertices \(x,y,z\) have identical open neighborhoods, then adding \(xy\) is safe for \(K_{4,4}-e\). The three vertices are pairwise nonadjacent before the addition. In a copy using \(xy\), the new edge must share an endpoint with the missing edge. Otherwise removing \(xy\) leaves \(K_{4,4}-M_2\) in \(G\). After interchanging the parts and names, let \(x\) be the deficient row, \(A\) the other three rows, and \(y,p,q\) the columns adjacent to \(x\). The set \(A\cup\{p,q\}\) lies in the common neighborhood of \(x,y,z\): the edge requirements give \(A\subseteq N_G(y)\) and \(p,q\in N_G(x)\). Moreover \(p\) is adjacent in \(G\) to all of \(A\). The rows \(\{x,y,z,p\}\) and columns \(A\cup\{q\}\) therefore give \(K_{4,4}-e\) already in \(G\), a contradiction.

The same proof works for a nonedge \(xy\) with identical open neighborhoods if every four-set \(D\subseteq N_G(x)\) has at least three common neighbors. In the proof take \(D=A\cup\{p\}\), choose a common neighbor \(z\) distinct from \(x,y\), and use \(q\) as the fourth row and \(D\) as the columns. If the only available \(z\) equals \(q\), use the column missed by \(x\) as the fourth row instead. That column is adjacent to all of \(A\) and is distinct from \(D\cup\{x,y,z\}\). In particular, an extremizer for the matching deletion with three vertices having identical open neighborhoods would settle \(14\to15\) at its order. A structural argument giving such an extremizer has not been established.

For the adjacent deletion \(F'=K_{4,4}-S_2\), two distinct vertices \(x,y\) with identical open neighborhoods suffice. Otherwise a fifteen-edge copy after adding \(xy\) must have its missing edge disjoint from \(xy\), since an incident missing edge would leave \(F'\) before the addition. Write the rows as \(\{x\}\cup A\) and columns as \(\{y\}\cup P\), with the missing edge incident to \(r\in P\). All vertices of \(A\cup P\) were adjacent to both \(x\) and \(y\) by equality of their neighborhoods. Thus the three rows \(A\) are complete to the four columns \(\{x,y\}\cup(P\setminus\{r\})\). The additional row \(r\) is adjacent to both \(x\) and \(y\), giving \(F'\) before the addition.

## Theorem Q. The fourteen-edge problem at Brown's coefficient

Put \(F=K_{4,4}-M_2\). Let \(G\) be an \(F\)-free graph on \(n\) vertices, and for a set \(A\) let \(c(A)=|\bigcap_{v\in A}N(v)|\). If \(\max_{|A|=3}c(A)=o(n^{1/3})\) along a sequence, then
\[
e(G)\le(1/2+o(1))n^{5/3}.
\]
More generally, for every fixed \(\epsilon>0\) there are \(\delta,\gamma>0\) such that \(e(G)\ge(1/2+\epsilon)n^{5/3}\) implies, for all sufficiently large \(n\),
\[
\sum_{\substack{|A|=3\\c(A)\ge\delta n^{1/3}}}\binom{c(A)}3
\ge\gamma n^3.
\]
Thus a positive proportion on the \(n^3\) scale of the \(K_{3,3}\) copies must extend on at least one side to triples with large common neighborhoods.

### Supersaturation at the \(K_{3,3}\) coefficient

Write \(m=e(G)\), and for each vertex \(v\) put
\[
b_v=\sum_{x\ne v}c(\{x,v\}),\qquad
t_v=\sum_{\substack{A\subseteq N(v)\\|A|=3}}\binom{c(A)-1}{2}.
\]
Thus \(\sum_v t_v\) counts copies of \(K_{3,3}\) with a specified root on either side, six per copy with its edges specified. For every integer \(j\ge0\), \(j\le 1+\binom j2\). Counting triples of neighbors of \(v\) through their other common neighbors gives
\[
\sum_{x\ne v}\binom{c(\{x,v\})}{3}
\le \binom{d(v)}3+t_v.
\]
Also \(6\binom j3\ge (j-2)_+^3\). Convexity therefore gives \((b_v-2n)_+^3/n^2\le d(v)^3+6t_v\). Taking cube roots, summing, and using Hölder yields
\[
\frac{(2m)^2}{n}-2m
\le \sum_v b_v
\le 2m n^{2/3} + 6^{1/3} n^{4/3}\left(\sum_v t_v\right)^{1/3}+2n^2.
\tag{Q.1}
\]
The left inequality follows from \(\sum_v b_v=\sum_v d(v)(d(v)-1)\). In particular, any graph with at least \((1/2+\epsilon)n^{5/3}\) edges has at least \(c_\epsilon n^3\) copies of \(K_{3,3}\) for large \(n\), where \(c_\epsilon>0\); this part needs no forbidden-pattern hypothesis.

### Four-cycle extensions

For a four-cycle with opposite pairs \(\{a,b\}\) and \(\{x,y\}\), its extensions to a \(K_{3,3}\) are ordered choices \(u\in N(x)\cap N(y)\), \(w\in N(a)\cap N(b)\) such that the four old vertices and \(u,w\) are distinct and \(uw\) is an edge. Regard each extension as an undirected auxiliary edge \(\{u,w\}\), with at most two possible orders. Two disjoint auxiliary edges would give \(F\), with \(\{a,b\}\) and \(\{x,y\}\) as the two full rows and two full columns. Thus the auxiliary edges form a star or have at most three edges. The assertion about intersecting edges follows because two incident edges \(uv,uw\) can only be met by \(uv'\) through \(u\), or by \(vw\); if \(vw\) is present the family is contained in that triangle.

Fix \(\lambda\ge1\) and count only extensions in which the two resulting triples both have codegree at most \(\lambda\). At a star centered at \(u\), extensions with \(u\) on the row side use the single triple \(\{a,b,u\}\) and give at most \(\lambda\) choices. Extensions in the other order use the single triple \(\{x,y,u\}\) and likewise give at most \(\lambda\) choices. The small triangle case has at most six ordered extensions. Hence the number of copies of \(K_{3,3}\) with both triple codegrees at most \(\lambda\) is \(O(\lambda C_4(G))\). Each copy is counted by at least one of its four-cycles. Theorem M gives \(C_4(G)=O(n^{8/3})\) for \(F\)-free graphs.

Taking \(\lambda=\max_{|A|=3}c(A)\) gives the first conclusion by (Q.1), with the case \(C_4(G)=0\) immediate. For the second conclusion, choose \(\lambda=\lfloor\delta n^{1/3}\rfloor\) with \(\delta\) small enough that \(O(\lambda n^{8/3})\le(c_\epsilon/2)n^3\). At least \((c_\epsilon/2)n^3\) copies then have one side of codegree greater than \(\lambda\), and counting through these triples proves the claim. \(\square\)

## Theorem R. Two-sided bounds for the domino

For the domino \(D\), there is an absolute \(\eta>0\) such that
\[
\left(\frac{47}{72(7/6)^{3/2}}-o(1)\right)n^{3/2}
\le \operatorname{ex}(n;D)
\le \left(\frac1{1+1/\sqrt2}-\eta\right)n^{3/2}
\]
for all sufficiently large \(n\). The explicit coefficients before the strict upper improvement are about \(0.518\) and \(0.586\). For large \(n\), \(f(n;6,7)=\operatorname{ex}(n;D)\), since the other seven-edge bipartite patterns on six vertices contain \(K_{2,3}\). Attaching one leaf to \(D\) also transfers the upper bound, with an added \(O(n)\), to \(f(n;7,8)\).

**Lower bound.** This is the partial-doubling construction of [Zhao, Cheng, Chi, Győri, Tompkins and Wang](https://arxiv.org/abs/2604.11366), with the fraction fixed at \(1/6\). They optimize the fraction to \(\sqrt{10}-3\). Start with a \(C_4\)-free polarity graph on \(N\) vertices with \((1/2-o(1))N^{3/2}\) edges. Double a set of \(\lfloor N/6\rfloor\) vertices, replace each edge with all possible edges between its fibers except when both ends are doubled, and use a two-edge star in that case. As in Theorem K, the average edge multiplier for a uniformly sampled doubled set is \(47/36+o(1)\). With \(N=\lfloor6n/7\rfloor\) the construction has at most \(n\) vertices, and isolated vertices give order \(n\). Every four-cycle must identify at least one opposite pair in its projection, since no edge lies within a fiber and the base is \(C_4\)-free. For any given edge of the new graph, at most one of its endpoints has a twin adjacent to its other endpoint. This follows from the use of stars between doubled fibers. Consequently all four-cycles through that edge also contain the same twin, making a domino impossible.

**Upper bound.** Use the setup of Lemma 3 with a fixed integer \(K\ge4\), calling a pair heavy when its codegree is greater than \(K\). The disjointness argument there still applies to the common neighborhoods of heavy partners at a fixed vertex. Write \(o_v\) for the size of their union. The argument in Lemma 3(b) still shows that for a fixed vertex \(v\) and fixed heavy partner \(c\) of \(v\), at most one edge counted from both ends has witness \(c\). There are at most \(d(v)/(K+1)\) such partners at \(v\). Thus all heavy codegrees sum to \(O(m)\) and \(\sum o_v\le m+m/(K+1)\).

There are \(O_K(m)\) four-cycles in which both pairs of opposite vertices are light. To count these at an edge \(uv\), use the intersecting family \(B(uv)\) from Lemma 3. If the family has at most three members, there are at most six orders of the remaining two vertices. Otherwise it is a star with center \(c\). If the center lies in the opposite pair with \(u\), there are at most \(K\) choices of the fourth vertex by \(c(\{u,c\})\le K\), and the same bound holds with \(v\) in place of \(u\). This proves the count.

All other light pairs of codegree at least two have only heavy pairs among their common neighbors. They have codegree exactly two, since three common neighbors \(v,w,w'\) with both \(\{v,w\}\) and \(\{v,w'\}\) heavy would violate disjointness at \(v\). For each witness \(v\) of such a pair, both endpoints are counted in \(o_v\). Using a baseline of one for each pair, and counting its excess of one at half weight through each witness, gives
\[
\sum_v d(v)^2-\frac12\sum_v o_v^2\le n^2+O_K(m).
\tag{R.1}
\]
Set \(t=1/\sqrt2\) and \(u_v=d(v)-(1-t)o_v\). As in (P.2), the left side of (R.1) is \(\sum_v u_v^2+2(1-t)\sum_v o_v(d(v)-o_v)\). Using Cauchy and \(\sum o_v\le m+m/(K+1)\) on the first sum gives \(\limsup m/n^{3/2}\le1/(1+t)\) by taking \(n\) to infinity first and then \(K\) to infinity.

To exclude equality in that limit superior, suppose there is a sequence with \(m/n^{3/2}\to1/(1+t)\). On a subsequence take \(K\to\infty\) slowly enough that the error in (R.1) stays \(o(n^2)\). This is possible by choosing the successive graph orders for each fixed \(K\) beyond the corresponding error threshold. The preceding bounds then give \(\sum o_v=m+o(m)\), \(\sum_v (u_v-\overline u)^2=o(n^2)\), \(\sum_v o_v(d(v)-o_v)=o(n^2)\), and \(\sum u_v^2=n^2+o(n^2)\). Label a vertex outgoing when \(o_v\ge d(v)/2\) and incoming otherwise. The total count of edges supported from both ends is \(o(m)\), and the count supported from neither end is \(o(m)\) as well, since \(\sum o_v=m+o(m)\). The minority incident count \(\sum_v\min(o_v,d(v)-o_v)\) is \(o(m)\) by Cauchy. Hence only \(o(m)\) edges join vertices of the same label.

The variance estimate and \(u_v\ge t d(v)\) give \(\sum_{d(v)>C\sqrt n}d(v)^2=o(n^2)\) at sufficiently large fixed \(C\). A wedge with endpoints of different labels uses an edge between vertices of the same label. Thus there are \(o(n^2)\) mixed-label wedges, by counting the same-label edges at degrees at most \(C\sqrt n\) and the remaining wedges by the tail bound. In (R.1) one can therefore subtract \(2|V_{\mathrm{out}}|\,|V_{\mathrm{in}}|\) from the right with error \(o(n^2)\), since all but \(o(n^2)\) mixed pairs have codegree zero. The left side is at least \(\sum u_v^2=n^2+o(n^2)\), forcing one label class to have size \(o(n)\). It meets \(o(m)\) edges by Cauchy and \(\sum d(v)^2=O(n^2)\), so all but \(o(m)\) edges would join vertices of the same label. This is a contradiction. \(\square\)

## A bound with uniform pair codegrees

Suppose a sequence of \(F=K_{4,4}-M_2\)-free graphs satisfies \(d(v)=(x+o(1))n^{2/3}\) for every vertex and \(c(\{v,w\})=(x^2+o(1))n^{1/3}\) for every distinct pair, uniformly, where \(x>0\) is fixed. Then \(x^3\le5/4\), so the edge coefficient is at most \(\tfrac12(5/4)^{1/3}=0.5386\ldots\).

Write \(q=n^{1/3}\), and let \(S=N(a)\cap N(b)\cap N(c)\) for three distinct roots. If \(|S|\ge5\), a vertex \(w\notin\{a,b,c\}\) can have at most two neighbors in \(S\). Three such neighbors and a fourth vertex of \(S\) distinct from \(w\) would make \(K_{4,4}-e\), which contains \(F\). Thus
\[
 \sum_{\{p,r\}\subseteq S}c(\{p,r\})
 \le 3\binom{|S|}{2}+\frac12\sum_{v\in S} d(v).
\]
Indeed the three roots contribute \(3\binom{|S|}{2}\), and every other vertex contributes at most half its degree into \(S\). The degree and codegree hypotheses give \(|S|\le (1/x+o(1))q\), uniformly, including \(|S|\le4\).

Fix an edge \(uv\), and form the clean cross graph \(L_{uv}\) from Theorem M. Its two side sizes are \((x+o(1))q^2\). Before removing the neighbors shared by \(u,v\), each vertex on a side has cross degree \((x^2+o(1))q\). The total loss of degree in either side from that removal is \(O(q^2)\): there are \(O(q)\) shared neighbors, each having degree \(O(q)\) into either neighborhood because it is distinct from each root. Thus \(L_{uv}\) has \((x^3+o(1))q^3\) edges, maximum degree \((x^2+o(1))q\), and its sum of squared degrees is \((2x^5+o(1))q^4\), the latter by Cauchy and the maximum degree bound.

Use the proof of (M.1) before replacing the support terms by the squares of their sums. In a domino-free bipartite link, all heavy pairs have common neighborhoods disjoint for a fixed endpoint, and an edge can be supported from at most one endpoint. For a heavy pair \(a,b\) in the side \(N(v)\), its number \(s_{ab}\) of common neighbors in the link is bounded by \(c(\{u,a,b\})\), and likewise on the other side. Therefore every \(s_{ab}\le(1/x+o(1))q\) and \(\sum s_{ab}\le e(L_{uv})/2\), summing over both sides. Heavy endpoint pairs and isolated four-cycles contribute \(O(e(L_{uv}))\) to the squared-degree bound. Each other pair of codegree two is counted via the heavy opposite pair, so its excess above the baseline one is charged at half weight per common neighbor. A heavy block of width \(s_{ab}\) supplies the two choices of common neighbor for its \(\binom{s_{ab}}2\) recipient pairs. Hence, writing \(a_L,b_L\) for the side sizes,
\[
\sum_{w\in L_{uv}}d_L(w)^2
\le a_L^2+b_L^2+\sum s_{ab}^2+O(e(L_{uv}))
\le (2x^2+\tfrac12 x^2+o(1))q^4.
\]
Comparing with the lower bound \((2x^5+o(1))q^4\) proves the claim. The uniform codegree hypothesis has not been proved for extremal hosts. \(\square\)

### A sharper bound from the three pair neighborhoods of a triple

Under the same uniform degree and codegree hypotheses,
\[
 x^3\le 1+\frac{22-\sqrt{239}}{49},\qquad
 \limsup_{n\to\infty}\frac{e(G)}{n^{5/3}}\le 0.521323835.
\]

For a triple \(A=\{a,b,c\}\) write \(S=N(A)\) and
\[
 T=\bigl(N(\{a,b\})\cup N(\{a,c\})\cup N(\{b,c\})\bigr)\setminus(S\cup A),
\]
where \(N(P)\) denotes the common neighborhood of a set \(P\). If \(|S|\ge5\), every \(w\notin A\) has at most two neighbors in \(S\). Moreover, if it has two, it has no neighbor in \(T\). Indeed, let \(p,r\) be its two neighbors in \(S\). If \(w\) is adjacent to \(t\in T\), relabel \(A\) so \(t\in N(\{a,b\})\). Choose a vertex \(s\in S\setminus\{p,r,w\}\). The rows \(a,b,c,w\) and columns \(p,r,s,t\) give \(F\), with the possible missing edges \(ct,ws\).

Suppose \(x^3=1+y\) with \(y>0\). Choose a triple along the sequence with maximum common neighborhood size, and pass to a subsequence on which \(x|S|/q\) tends to a limit \(\mu\). The preceding bound on \(|S|\) gives \(\mu\le1\). In the link argument above, retaining this actual maximum in \(\sum s_{ab}^2\le(\max_A|N(A)|)\,e(L_{uv})/2\) gives \(2x^5\le 2x^2+\mu x^2/2\), so \(\mu\ge4y\). In particular \(|S|\ge5\) for large \(n\).

Outside \(S\cup A\) the three pair neighborhoods in the definition of \(T\) are disjoint. Uniformity therefore gives \(x|T|/q\to \nu=3(1+y-\mu)\). Choose a uniformly random vertex outside \(A\), and let \(X,Y\) be its degrees into \(S,T\), respectively. Counting neighbors and ordered pairs of neighbors using the uniform hypotheses yields
\[
 \mathbb E X=\mu+o(1),\quad
 \mathbb E X(X-1)=\mu^2+o(1),\quad
 \mathbb E Y=\nu+o(1),\quad
 \mathbb E Y(Y-1)=\nu^2+o(1),\quad
 \mathbb E XY=\mu\nu+o(1).
\]
Removing the three roots contributes only \(O(q^2)=o(n)\) to any of these sums before division by \(n\). Since \(X\le2\) and \(X=2\) forces \(Y=0\), the masses of \(X=1,0\) tend to \(p_1=\mu-\mu^2\), \(p_0=1-\mu+\mu^2/2\), and the contributions to \(\mathbb E Y\) on those events tend to \(\mu\nu\), \((1-\mu)\nu\).

For nonnegative integer \(j\), both \(j(j-1)\ge 6j-12\) and \(j(j-1)\ge 2j-2\). Apply the first when \(X=1\), the second when \(X=0\), and take limits. This gives
\[
 \nu^2\ge 6\mu\nu-12p_1+2(1-\mu)\nu-2p_0.
\]
The right side minus the left, after inserting \(\nu=3(1+y-\mu)\), is a concave quadratic in \(\mu\). At \(\mu=4y\) it equals \(-49y^2+44y-5\), and at \(\mu=1\) it equals \(18y-1-9y^2\). If \((22-\sqrt{239})/49<y\le1/4\), both endpoint values are positive, so the quadratic is positive throughout \([4y,1]\). This contradicts the inequality and proves the bound. \(\square\)

The exclusion used here has a version without any uniformity assumption. Write \(p_i\) for the fraction of vertices outside \(A\) with \(i\) neighbors in \(S\), let \(\nu\) be their average degree into \(T\), and let \(J\) be their average product of degrees into \(S\) and \(T\). Then their average \(Y(Y-1)\) is at least \(4J+2\nu-12p_1-2p_0\). All these moments can be computed from degrees and pair codegrees on \(S\cup T\). The remaining obstacle is to relate the resulting inequalities across triples without assuming that the pair codegrees concentrate.

### The three pair neighborhoods counted separately

The same uniform hypotheses in fact give
\[
 x^3\le 2-\frac{2\sqrt5}{5},\qquad
 \limsup_{n\to\infty}\frac{e(G)}{n^{5/3}}\le 0.517010212 .
\]
Use \(A,S,T,\mu,y\) as above. Write \(T_1,T_2,T_3\) for the three disjoint pieces of \(T\), corresponding to the pairs of \(A\). For \(p\in S\) write \(W_p\) for the vertices outside \(A\cup T\) whose only neighbor in \(S\) is \(p\). Write \(Y_i(w)=|N(w)\cap T_i|\) and \(Y(w)=\sum_iY_i(w)\).

For any \(i\) and fixed \(p\), the sets \(N(w)\cap T_i\) of size at least two for \(w\in W_p\) are disjoint except for repeats of identical two-sets. Indeed, suppose \(w,w'\in W_p\) have a shared neighbor \(t\in T_i\) and have distinct additional neighbors \(u\in N(w)\cap(T_i\setminus\{t\})\) and \(u'\in N(w')\cap(T_i\setminus\{t\})\). The two base rows for \(T_i\) together with \(w,w'\) and the columns \(p,t,u,u'\) give \(F\). Thus an intersecting pair with both sets of size at least two must consist of identical two-sets. In particular, the total of \(Y_i(w)\) over \(w\in W_p\) with \(Y_i(w)\ge3\) is at most \(|T_i|\). Discarding all vertices with any \(Y_i(w)\ge3\) loses only \(O(|S||T|)\) from the sum of their \(Y(w)\) over the classes \(W_p\), since for every other piece their contribution is at most two.

Fix distinct \(i,j\). If \(w\in W_p\) has \(Y_i(w)=2\) and is adjacent to \(t\in T_i,t'\in T_j\), no other \(w'\in W_p\) is adjacent to both \(t,t'\). Otherwise take the two base rows for \(T_i\) and rows \(w,w'\), and use columns \(p,t,t',u\), where \(u\ne t\) is the other \(T_i\)-neighbor of \(w\). The columns \(p,t\) are full. The column \(t'\) misses one of the base rows and the only possible miss at \(u\) is \(w'\), so these edges give \(F\). The same exclusion holds interchanging \(i,j\). Therefore the remaining rows in \(W_p\) satisfy
\[
 \sum_{w\in W_p}\sum_{i<j} Y_i(w)Y_j(w)\mathbf1_{\max\{Y_i(w),Y_j(w)\}=2}
 \le\sum_{i<j}|T_i||T_j|,
\]
where the sum over \(w\) excludes the discarded vertices. For three integers in \(\{0,1,2\}\), the inner sum is at least \(4(Y(w)-3)_+\), by checking \(Y=4,5,6\); it is nonnegative at the other totals. This proves the deterministic inequality
\[
 4\sum_{w\notin A:\ |N(w)\cap S|=1} (Y(w)-3)_+
 \le |S|\sum_{i<j}|T_i||T_j|+O(|S||T|+|T|^2).
\]
The extra \(O(|T|^2)\) accounts for the vertices of \(T\) omitted from the classes, which are each of degree at most \(|T|\) into \(T\).

Under uniformity, all \(|T_i|/q\) tend to \((1+y-\mu)/x\). The left side divided by \(n\) has lower limit at least \(4(\mu\nu-3p_1)=12\mu y\), by the moment identities above. The right side divided by \(n\) tends to \(3\mu(1+y-\mu)^2/x^3\). Since \(\mu\ge4y>0\) and \(\mu\le1\), this gives \(4y(1+y)\le (1+y-\mu)^2\le (1-3y)^2\). For \(y\le1/4\) it forces \(y\le1-2\sqrt5/5\), as claimed. \(\square\)

### Concentration in average suffices

The upper coefficient \(0.517010212\) also holds if the average degree is \((x+o(1))n^{2/3}\) and the pair codegrees satisfy only
\[
 \sum_{\{u,v\}}\big|c(\{u,v\})-x^2n^{1/3}\big|=o(n^{7/3}).
 \tag{1}
\]
In particular, individual exceptional vertices or pairs can be present. Here \(x>0\) is fixed and the hosts are still assumed to avoid \(F=K_{4,4}-M_2\).

Write \(q=n^{1/3}\), and assume \(y=x^3-1>0\). The identity \(2\sum_{\{u,v\}}c(\{u,v\})=\sum_v d(v)(d(v)-1)\) and (1) give \(\sum_v(d(v)-xq^2)^2=o(nq^4)\). Remove vertices of degree greater than \(2xq^2\), then prune while a vertex has degree less than \(xq^2/4\). In the first step only \(o(n)\) vertices and \(o(nq^2)\) edges are lost. If the pruning step removed a positive fraction of the original vertices, the set of all removed vertices would have original degree sum \((x+o(1))q^2\) times its size by Cauchy's inequality and the degree variance bound. Its degree sum divided by two is a lower bound on the edges lost, contradicting the pruning threshold and the negligible first step. Thus in total only \(o(n)\) vertices are removed. The losses in the sum of the codegrees are at most \(\sum_v\binom{d(v)}2\) over the removed vertices, which is \(o(nq^4)\) by the variance bound. Relabel the remaining order as \(n\). Condition (1) and the degree variance bound continue to hold, and all degrees are now \(\Theta(q^2)\).

The argument in *Large common neighborhoods force dense linear triple systems* gives \(c(A)=O(q)\) for every triple \(A\) after this pruning and \(\sum_P c(P)^3=O(n^3)\) for pairs \(P\). It follows from (1) by Cauchy's inequality on the first and third powers of the absolute deviations that \(\sum_P(c(P)-x^2q)^2=o(n^2q^2)\).

**Many triples with large common neighborhoods.** Fix \(0<\varepsilon<4y\). For each edge use the cross graph \(L_{uv}\) and the heavy pair widths \(s_{ab}\) from the uniform-degree proof. Equations (M.2) and \(8C_4(G)=\operatorname{tr}A_G^4-O(\sum_v d(v)^2)\) give \(\sum_{uv}e(L_{uv})=(x^4/2+o(1))q^8\) by the pair-codegree second moment. The sum of the link vertex counts is at most \(\sum_v d(v)^2=(x^2+o(1))q^7\). Cauchy's inequality over all link vertices then gives \(\sum_{uv}\sum_{w\in L_{uv}}d_{L_{uv}}(w)^2\ge(x^6-o(1))q^9\). The sum of the squared part sizes in the links is at most \(\sum_v d(v)^3=(x^3+o(1))q^9\). Applying the heavy-width inequality from that proof therefore yields
\[
 \sum_{uv}\sum_{ab}s_{ab}^2\ge (x^3y-o(1))q^9,\qquad
 \sum_{uv}\sum_{ab}s_{ab}\le (x^4/4+o(1))q^8.
\]
Here each inner sum runs over the heavy pairs on both sides. Widths below \((4y-\varepsilon)q/x\) can supply only \((x^3(y-\varepsilon/4)+o(1))q^9\) of the square sum. Each larger width arises from a triple \(A\) with \(s_A=c(A)\ge(4y-\varepsilon)q/x\), by taking one of its members as the root of a link and one of its common neighbors as the other root. Such a triple occurs in at most \(3s_A=O(q)\) link counts, each of weight \(O(q^2)\). There are consequently \(\Omega_{x,\varepsilon}(n^2)\) qualifying triples.

For a fixed pair \(P\), the qualifying triples containing \(P\) have common neighborhoods whose intersections have size at most one, as in the linear triple system argument. Their number is at most \(O_{x,\varepsilon}(c(P)^2/q^2)\). By the pair-codegree second moment, only \(o(n^2)\) qualifying triples touch a pair for which \(c(P)\) differs from \(x^2q\) by more than \(o(q)\), choosing the tolerance to tend to zero sufficiently slowly. After discarding them, each pair occurs in only \(O_{x,\varepsilon}(1)\) qualifying triples. Take a linear subset \(\mathcal H\) of \(\Omega_{x,\varepsilon}(n^2)\) triples by greedily removing conflicts.

**Choosing a triple with representative local moments.** For each \(A\in\mathcal H\), let \(S_A,T_A\) be its triple and remaining pair neighborhoods as before. All these sets have size \(O(q)\). A vertex \(v\) belongs to \(S_A\cup T_A\) only if at least two vertices of \(A\) belong to \(N(v)\). By linearity it belongs to at most \(\binom{d(v)}2=O(q^4)\) such unions. Summing degree errors over all these unions gives \(O(q^4)\sum_v|d(v)-xq^2|=o(q^9)\).

A fixed pair \(\{p,t\}\) belongs to \(O(c(\{p,t\})^2)\) of the required local pair sums, namely pairs both in \(S_A\) or one in \(S_A\) and one in \(T_A\). In either case at least two vertices of \(A\) are adjacent to both \(p,t\), and that pair determines at most one selected triple. Only deficits of codegrees below \(x^2q\) need be controlled. On such pairs the multiplicity is \(O(q^2)\), so the sum of these deficits in the local counts is \(O(q^2)\sum_P(x^2q-c(P))_+=o(q^9)\). Choose a triple in \(\mathcal H\) for which the total degree error and the total pair deficit in these sums are both \(o(q^3)\), which is possible by averaging.

For this triple, pass along a subsequence on which \(x|S_A|/q\to\mu\). The lower bound on its width gives \(\mu\ge4y-\varepsilon\). The upper bound on the off-root pair count in \(S_A\), together with the lower pair-codegree sum and the degree estimates just obtained, gives \(\mu\le1\), as in the uniform proof. The good pair codegrees in \(A\) give \(x|T_i|/q\to1+y-\mu\) for each piece \(T_i\). For the random vertex outside \(A\), the preceding estimates give \(\mathbb E X=\mu+o(1)\), \(\mathbb E X(X-1)\ge\mu^2-o(1)\) and \(\mathbb E XY\ge3\mu(1+y-\mu)-o(1)\). Since \(X\le2\) and \(X=2\) implies \(Y=0\), these yield \(\Pr(X=1)\le\mu-\mu^2+o(1)\) and
\[
 \mathbb E[\mathbf1_{X=1}(Y-3)_+]\ge 3\mu y-o(1).
\]
The deterministic packing inequality for the three pieces of \(T_A\) now gives \(4y(1+y)\le(1+y-\mu)^2\). Use \(\mu\ge4y-\varepsilon\) and \(\mu\le1\), then send \(\varepsilon\) to zero. This gives \(y\le1/4\) and \(4y(1+y)\le(1-3y)^2\), yielding the same coefficient. \(\square\)

## Theorem S. The twelve-to-thirteen step on nine vertices

For every sufficiently large \(n\),
\[
 f(n;9,12)\le\left(\frac{1+3\sqrt5}{11}+o(1)\right)n^{3/2}
 < f(n;9,13),\qquad
 f(n;9,13)\ge(1/\sqrt2-o(1))n^{3/2}.
\]
The upper coefficient is \(0.70075\ldots\). The proof applies triangle removal to a graph of pairs with at least two common neighbors.

### Upper bound at twelve edges

Let \(W\) have three vertices \(a,b,c\) and two distinct new vertices joined to both ends of each of \(\{a,b\},\{a,c\},\{b,c\}\). The six new vertices are all distinct. This is a nine-vertex, twelve-edge bipartite graph. Work in a \(W\)-free graph, write \(c(u,v)=|N(u)\cap N(v)|\), and fix a constant \(K\ge8\). Call a pair heavy if \(c(u,v)>K\).

For any \(u,v\), the heavy-pair graph on \(S=N(u)\cap N(v)\) is a matching. A path \(a,b,c\) of two heavy edges inside \(S\) gives \(W\): use \(u,v\) as the witnesses for \(\{a,c\}\), and choose two fresh witnesses for each heavy edge. Avoiding \(a,b,c,u,v\) and previously chosen witnesses costs at most seven choices at each heavy edge.

Each heavy pair sends \(\binom{c(u,v)}2\) incidences to unordered pairs of its common neighbors. The matching bound shows that a recipient of codegree \(j\) receives at most \(j/2\). Therefore
\[
K\sum_{\mathrm{heavy}}c(u,v)
\le 2\sum_{\mathrm{heavy}}\binom{c(u,v)}2
\le\sum_{\{u,v\}}c(u,v).
\tag{S.1}
\]
Using \(K=8\) first gives \(\sum_{\{u,v\}}c(u,v)=O(n^2)\) and \(\sum_v d(v)^2=O(n^2)\), with absolute constants. Discard edges incident to vertices with \(d(v)>n^{3/4}\); this loses \(O(n^{5/4})\) edges. Thus we may assume maximum degree \(o(n)\) and use an arbitrary fixed \(K\ge8\). By (S.1) the heavy pairs then contribute \(O(n^2/K)\) to the codegree sum.

Let \(R\) be the graph on the same vertices with an edge at each pair of codegree between \(2\) and \(K\). Each triangle of \(R\) either has a common neighbor in \(G\), or contains a two-edge path of \(G\) on its three vertices. Otherwise its three witness sets are pairwise disjoint and avoid the three vertices themselves, giving \(W\). The two cases account for at most \(\sum_v\binom{d(v)}3=o(n^3)\) and \(\sum_v\binom{d(v)}2=O(n^2)\) triangles, respectively. The [triangle removal lemma](https://arxiv.org/abs/1006.1300) gives a set of \(o(n^2)\) edges whose removal makes \(R\) triangle-free.

If a light sender pair has codegree at least five, choose three of its common neighbors with no heavy pairs among them, using the matching bound. They form a triangle of \(R\), so at least one of its pairs belongs to the removed set. A removed edge of \(R\) can receive from at most \(\binom K2\) senders. Hence for fixed \(K\) such light pairs have total codegree \(o(n^2)\). Delete them also from the triangle-free graph, leaving a triangle-free graph \(R'\) consisting of codegrees \(2,3,4\). All pairs outside \(R'\) have codegree at most one, except for pairs contributing \(O(n^2/K)+o(n^2)\).

Let \(m=e(G)\), \(x=2m/n^{3/2}\), and \(r=2e(R')/n^2\). Comparing \(\sum \binom{d(v)}2\) to the codegree sum using a baseline of one and an excess of at most three per edge of \(R'\) yields
\[
x^2\le 1+3r+O(1/K)+o(1).
\tag{S.2}
\]
Let \(P\) be the neighborhood of a maximum-degree vertex in \(R'\), \(Q=V\setminus P\), and \(p=|P|/n\). The set \(P\) is independent in \(R'\), and the sum of degrees on \(Q\) is at most \(|P||Q|\). Thus \(e(R'[Q])\le |P||Q|-e(R')\). Write \(d_P(v)=|N_G(v)\cap P|\), and define \(d_Q(v)\) similarly. Counting wedges in \(G\) with endpoints in the same part gives
\[
\begin{aligned}
 \sum_v d_P(v)^2 &\le |P|^2+O(n^2/K)+o(n^2),\\
 \sum_v d_Q(v)^2 &\le |Q|^2+6\bigl(|P||Q|-e(R')\bigr)+O(n^2/K)+o(n^2).
\end{aligned}
\]
Here each retained internal pair of \(R'\) adds at most three to the codegree sum, and the other exceptional pairs are covered by the error. Cauchy's inequality, applied to the two degree sums, now yields
\[
x\le p+\sqrt{(1-p)^2+6p(1-p)-3r+O(1/K)+o(1)}
+O(1/\sqrt K)+o(1).
\]
Take a subsequence approaching the limit superior of \(x\), with \(K\to\infty\) slowly enough to preserve the errors, and with \(p,r\) convergent. The limit values obey the inequalities with zero error. If \(x\le1\) the desired bound holds. Otherwise substitute \(3r\ge x^2-1\) from (S.2), subtract \(p\) and square to get
\[
2x^2-2\le (2x+4)p-6p^2\le (x+2)^2/6.
\]
Hence \(11x^2-4x-16\le0\), so \(m/n^{3/2}=x/2\le(1+3\sqrt5)/11\) in the limit. This upper bounds \(f(n;9,12)\).

### Lower bound at thirteen edges

A nonbipartite thirteen-edge pattern has a quadratic lower bound, and one containing \(K_{2,3}\) has the lower bound from Füredi's theorem. Consider a bipartite pattern avoiding \(K_{2,3}\). The smaller part cannot have size two. With parts \(3+6\), counting neighbor pairs in the three-vertex part gives at least \(5\binom22+\binom32=8\) from the degrees on the other side. But the three pairs can have total codegree at most six. Thus the parts have sizes \(4+5\).

The five column degrees cannot include four: the other four columns would have degree at most two to avoid a \(K_{2,3}\) with the full column, making the total at most twelve. They cannot include zero for the same total-edge reason. If a column has degree one, all others have degree three and miss four different rows to avoid \(K_{2,3}\) in the opposite orientation. The graph is then the cube with a leaf and contains \(Q_3-v\). Otherwise the column degrees are \(3,3,3,2,2\). The three degree-three columns miss different rows, so after relabeling they are \(X_{ab},X_{ac},X_{bc}\), where \(X_{ij}\) is adjacent to \(i,j,d\) among the rows \(\{a,b,c,d\}\). Any pair involving \(d\) already has codegree two. The two degree-two columns must therefore use different pairs among \(\{a,b,c\}\), say \(Y_{ab}\) and \(Y_{ac}\).

Both patterns are avoided by the double blow-up of a \(C_4\)-free graph. For the first this follows from Theorem D. For the second, use the fact that in any four-cycle with distinct row projections the two columns must project to the same vertex. If \(d,a\) projected to distinct vertices, the columns \(X_{ab},X_{ac}\) would merge. Then if \(a,b\) projected to distinct vertices, \(X_{ab},Y_{ab}\) would merge as well, giving three vertices in one fiber. So \(a,b\) must merge, and likewise \(a,c\) must merge, also impossible. Thus \(a,d\) merge. Now \(d\) projects apart from both \(b\) and \(c\), so \(X_{ab}\) merges with \(X_{bc}\), and \(X_{ac}\) also merges with \(X_{bc}\), again impossible. The doubled polarity construction of Theorem D gives the uniform \(1/\sqrt2\) lower coefficient. Comparing the two coefficients proves the strict step. \(\square\)

## Theorem T. Doubling the paths in a bipartite graph's subdivision

Let \(B\) be any fixed bipartite graph with at least one edge. Replace each edge by two paths of length two, with all new internal vertices distinct, and write \(W(B)\) for the resulting graph. Then
\[
\operatorname{ex}(n;W(B))=(1/2+o(1))n^{3/2}.
\]
The same asymptotic holds when some edges of \(B\) give one path of length two instead of two, provided at least one edge still gives two paths. In the notation of #766, if \(v(B)=h\) and \(e(B)=s\), this supplies patterns with leading upper coefficient \(1/2\) at \((k,l)=(h+s+j,2s+2j)\) for each \(1\le j\le s\), as well as at parameters obtained by adding leaves or isolated vertices. In particular \(f(n;7,8)=(1/2+o(1))n^{3/2}\). For the upper bound take \(B=P_3\); for the lower bound, any bipartite pattern on seven vertices with eight edges has a four-cycle. In part sizes \(2+5\) this follows from two columns of degree two. In sizes \(3+4\) the four column degrees summing to eight yield at least four neighbor pairs on the three-vertex side, and there are only three distinct pairs.

**Proof.** Work in a \(W(B)\)-free graph \(G\). Put \(h=v(B)\), \(s=e(B)\), and choose a fixed threshold \(K_0>h+2s\). Fix an edge \(e_0\) of \(B\). A pair of vertices of \(G\) is heavy if it has codegree greater than \(K_0\). For any common neighborhood \(S=N(u)\cap N(v)\), the heavy-pair graph on \(S\) is \((B-e_0)\)-free, with the vertex set of \(B\) retained in this deletion. Indeed a copy of \(B-e_0\) via heavy pairs could use \(u,v\) as the two middle vertices for the missing edge, and choose two fresh middle vertices for every other edge from its heavy common neighborhood. The threshold allows the choices to avoid all branch and previously chosen middle vertices.

For some fixed \(\xi>0\) and \(C\), the number of heavy-pair edges on \(S\) is at most \((1-\xi)\binom{|S|}{2}+C\). This follows even for nonbipartite \(B\), by excluding a complete graph on \(h\) vertices and using Turán's theorem. Count incidences from each heavy pair to all pairs of its common neighbors. This gives
\[
\sum_{\mathrm{heavy}}\binom{c(u,v)}2
\le(1-\xi)\sum_{\{u,v\}}\binom{c(u,v)}2+C\binom n2.
\]
Pairs of codegree at most \(K_0\) contribute \(O_{K_0}(n^2)\), so the whole binomial sum is \(O_B(n^2)\). In particular \(\sum_{\{u,v\}}c(u,v)^2=O_B(n^2)\), by also counting the pairs of codegree one. For a larger fixed \(K\), the total codegree of pairs with codegree greater than \(K\) is therefore \(O_B(n^2/K)\).

The sum of squared degrees is \(O_B(n^2)\) as well, since \(\sum_{u<v}c(u,v)=\sum_v\binom{d(v)}2\). Discard edges at vertices of degree exceeding \(n^{3/4}\), losing \(o(n^{3/2})\) edges. On the remaining vertex set let \(R\) have edges at pairs with codegree between two and \(K\). An apparent copy of \(B\) in \(R\) could be turned into a copy of \(W(B)\) unless some witness for one of its edges is a branch vertex, or the same witness is available for two different edges. The first event requires a two-edge path among three chosen branch vertices, and the second requires three of the branch vertices to have a common neighbor. The two numbers of such triples are \(O(n^2)\) and \(\sum_v\binom{d(v)}3=o(n^3)\), respectively. With the other branch vertices chosen in at most \(n^{h-3}\) ways, there are \(o(n^h)\) copies of \(B\) in \(R\). If \(h=2\), \(W(B)=C_4\) directly.

By the [graph removal lemma](https://arxiv.org/abs/1006.1300), deleting \(o(n^2)\) edges makes \(R\) \(B\)-free. Since \(B\) is bipartite, \(\operatorname{ex}(n;B)=o(n^2)\), so \(R\) already has only \(o(n^2)\) edges. Pairs of codegree at most one contribute at most \(\binom n2\), those in \(R\) contribute \(o(n^2)\) for fixed \(K\), and the remaining codegree contribution is \(O_B(n^2/K)\). Cauchy on the degree sum, followed by \(n\to\infty\) and then \(K\to\infty\), proves the upper bound. Every pattern in the statement contains a four-cycle and is a subgraph of \(W(B)\), so the polarity lower bound gives the matching coefficient. \(\square\)

### A smaller coefficient for the nine-vertex doubly subdivided triangle

The upper coefficient in Theorem S improves to
\[
\frac{17+\sqrt{15903}}{211}=0.6782\ldots.
\]
Use its light-pair graph \(R\), deleted edge set, and heavy threshold. A sender of codegree four either is charged to a deleted edge as in Theorem S, or the heavy graph on its four common neighbors is a perfect matching. In the latter case, write the sender as \(\{a,b\}\), and the heavy edges on its common neighbors as \(\{x,y\},\{z,w\}\).

If a nonmatching recipient \(\{x,z\}\) has codegree at least four, it must have codegree exactly four with common neighbors \(\{a,b,y,w\}\). Otherwise \(W\) can be built with branches \(x,y,z\) by using \(a,b\) for \(\{y,z\}\) and two witnesses outside \(\{a,b,y\}\) for \(\{x,z\}\), followed by two fresh witnesses for the heavy \(\{x,y\}\). This gives \(c(x,z)=4\) and \(y\in N(x)\cap N(z)\); the same argument with \(w\) in the branch triple gives \(w\in N(x)\cap N(z)\). The pair \(\{y,w\}\) then has four common neighbors \(a,b,x,z\). A fifth would give \(W\) on branches \(x,y,w\) by using \(a,b\) for \(\{x,w\}\), and \(z\) and the fifth common neighbor for \(\{y,w\}\), then filling the heavy pair \(\{x,y\}\). Thus the six vertices form a \(K_{2,2,2}\) with each of its three within-part pairs of codegree exactly four.

There are \(o(n^2)\) such copies for fixed \(K\). Indeed every pair on these six vertices has codegree at least two. The heavy graph has no triangle, since one could select two distinct witnesses for each of its three edges, giving \(W\). By \(R(3,3)=6\), the six vertices therefore contain a light triangle. At least one pair of this triangle was deleted in the triangle removal step of Theorem S. For a fixed deleted pair of codegree at most \(K\), a within-part occurrence in such a copy determines the other four vertices. A cross-part occurrence gives at most \(\binom K2\) choices for the third part, and that pair determines the rest. In either case the number of copies through the deleted edge is bounded in terms of \(K\). This proves the claim.

Write \(r_i=2|\{uv\in E(R'):c(u,v)=i\}|/n^2\). All but \(o(n^2)\) of the retained codegree-four senders each give four incidences to codegree-two or codegree-three recipients. Each such recipient receives at most one or three incidences, respectively. Losing recipients deleted from \(R'\) costs \(o(n^2)\) incidences for fixed \(K\). Hence \(4r_4\le r_2+3r_3+o(1)\), and, with \(r=r_2+r_3+r_4\),
\[
r_2+2r_3+3r_4\le(17/7)r+o(1).
\]
This replaces (S.2) by \(x^2\le1+(17/7)r+O(1/K)+o(1)\). The other inequality in that proof remains valid. At a limit with \(x>1\), substituting \(r\ge(7/17)(x^2-1)\) and squaring now gives
\[
(38/17)(x^2-1)\le (2x+4)p-6p^2\le(x+2)^2/6 .
\]
Thus \(211x^2-68x-296\le0\). Dividing the upper root by two gives the stated coefficient. \(\square\)

## Theorem U. The sharp coefficient for arbitrary doubled subdivisions

Theorem T holds for every fixed simple graph \(B\) with at least one edge, including nonbipartite \(B\). In particular the coefficient in Theorem S at twelve edges is \(1/2\). More precisely,
\[
 f(n;8,10)=(1/2+o(1))n^{3/2},
 \qquad
 f(n;9,11),\ f(n;9,12)=(1/2+o(1))n^{3/2},
 \qquad
 f(n;10,13)=(1/2+o(1))n^{3/2}.
\]
The equal leading coefficients at \(k=9,l=11,12\) require an exact comparison. This is proved below using the classification at twelve edges and edge transitivity.

### A weighted partition lemma

For fixed \(r\ge2\), \(C>0\), and \(\epsilon>0\), let \(H\) be a \(K_r\)-free graph on \(N\) vertices with nonnegative edge weights satisfying \(\sum_{e\in E(H)}w(e)^2\le C N^2\). Its vertices have a partition into a bounded number of parts \(P_i\), with the bound depending only on \(r,C,\epsilon\), such that
\[
 \sum_i\sqrt{w(E(H[P_i]))}\le\epsilon N.
\]
For \(r=2\) the graph is edgeless. For the induction, choose a small \(\delta>0\) with \((C\delta/2)^{1/4}\le\epsilon/2\). As long as the graph on the remaining vertices has a vertex of degree at least \(\delta N\), take its whole neighborhood in that graph as a block and remove the block from consideration. These are at most \(1/\delta\) disjoint \(K_{r-1}\)-free blocks, and in a block of size \(b\ge\delta N\) the sum of squared weights is at most \((C/\delta^2)b^2\). Apply the induction statement to each block with tolerance \(\epsilon/2\) and add their bounds. On the leftover part there are at most \(\delta N^2/2\) edges, so Cauchy gives weighted edge sum at most \((C\delta/2)^{1/2}N^2\). The square root of this contribution is at most \(\epsilon N/2\). This proves the lemma.

### Applying the lemma to codegrees

Use the heavy-pair argument of Theorem T, which already gives \(\sum_{\{u,v\}}c(u,v)^2=O_B(n^2)\) for arbitrary \(B\). After discarding edges at vertices of degree greater than \(n^{3/4}\), form the graph \(R\) of **all** pairs of codegree at least two. As in Theorem T, a copy of \(B\) in \(R\) either gives \(W(B)\), has a witness among its branch vertices, or has two edges with a shared witness. The last two events account for \(o(n^h)\) copies, with \(h=v(B)\). Thus there is a set of \(o(n^2)\) edges whose deletion makes \(R\) \(B\)-free and hence \(K_h\)-free. The case \(h=2\) follows directly from the four-cycle bound.

Put weight \(c(u,v)-1\) on every edge of \(R\). The sum of squared weights is \(O_B(n^2)\), and the total weight of the removed edges is \(o(n^2)\) by Cauchy. Apply the weighted partition lemma to the graph after removal. The number of parts is fixed as \(n\to\infty\), so restoring the removed edges to the weight calculation changes the sum of square roots by at most \(o(n)\). Thus for each fixed \(\epsilon>0\) there is a partition with
\[
 \sum_i \sqrt{W_i}\le\epsilon n+o(n),\qquad
 W_i=\sum_{\{u,v\}\subseteq P_i}(c(u,v)-1)_+ .
\]

Let \(d_i(v)=|N(v)\cap P_i|\) and \(D_i=\sum_v d_i(v)\). Counting common neighbors of pairs inside \(P_i\) gives \(\sum_v d_i(v)^2\le |P_i|^2+2W_i+D_i\), whence
\[
D_i\le \sqrt n\bigl(|P_i|+\sqrt{2W_i}+\sqrt{D_i}\bigr).
\]
Since \(e(G)=O(n^{3/2})\) by the codegree bound and there are a bounded number of parts, \(\sum_i\sqrt{D_i}=O(n^{3/4})\) for fixed \(\epsilon\). Summing and letting \(\epsilon\to0\) gives \(2e(G)\le (1+o(1))n^{3/2}\). The ignored edges have lower order. The four-cycle lower bound proves the claimed asymptotic, also for patterns obtained by retaining only one of the two paths for certain edges.

For the displayed values of \(f\), use \(B=K_3\), with two doubled edges for \((k,l)=(8,10)\), all three for \((9,12)\), a pendant leaf for \((10,13)\), and a spanning edge deletion for \((9,11)\). For the lower bounds it suffices to check that every bipartite graph with the specified sizes contains \(C_4\). If its smaller part has size \(a\), then \(\sum_{v\text{ on larger side}}\binom{d(v)}2\) must be at most \(\binom a2\) in a \(C_4\)-free graph. The lower bound on this sum with degrees differing by at most one exceeds that capacity for each possible part size in all four cases. For \((10,13)\) and \(a=5\), the minimum is \(3\binom32+2\binom22=11>\binom52\). The other cases give the strict inequality with smaller part sizes, as in Theorems H and N. \(\square\)

## Theorem V. A sharp coefficient for a bipartite pattern with one side of maximum degree two

Let \(F\) be a fixed bipartite graph with parts \(A,D\), with \(d_F(z)\le 2\) for \(z\in D\). Let \(t=\max_{\{x,y\}\subseteq A}|N_F(x)\cap N_F(y)|\), and assume \(t\ge2\). Then
\[
 \operatorname{ex}(n;F)=\left(\frac{\sqrt{t-1}}2+o(1)\right)n^{3/2}.
\]
If \(t\le1\), the same method gives \(\operatorname{ex}(n;F)=o(n^{3/2})\). The upper bound for \(t\ge2\) in particular applies to the graph obtained by replacing each edge of an arbitrary fixed simple graph by \(t\) internally disjoint paths of length two.

**Proof.** Start with this last graph, denoted \(W_t(B)\), for a fixed graph \(B\) on \(h\) vertices with \(s\ge1\) edges. Work in a \(W_t(B)\)-free graph \(G\). The graph \(P\) of pairs with codegree greater than \(K_0=h+ts\) is \(B\)-free. Indeed, for a copy of \(B\) in \(P\), choose \(t\) fresh common neighbors for each branch pair, avoiding branch vertices and all previously chosen neighbors. In particular \(P\) is \(K_h\)-free. Thus on any common neighborhood \(S\), at most \((1-\xi)\binom{|S|}{2}+C\) pairs belong to \(P\), where \(\xi>0\) and \(C\) depend only on \(h\). Count ordered pairs of opposite pairs of four-cycles in \(G\), with the first pair belonging to \(P\). By summing over the second pair this gives
\[
 \sum_{uv\in E(P)}\binom{c(u,v)}2
 \le (1-\xi)\sum_{u<v}\binom{c(u,v)}2+C\binom n2.
\]
The pairs outside \(P\) contribute \(O_{B,t}(n^2)\) to the sum on the right, so \(\sum_{u<v}c(u,v)^2=O_{B,t}(n^2)\).

Discard the edges incident to vertices of degree greater than \(n^{3/4}\), as in Theorem T. The lost edges number \(o(n^{3/2})\). Let \(R\) consist of pairs of codegree at least \(t\), with weight \(w(u,v)=c(u,v)-(t-1)\) on those pairs. Every copy of \(B\) in \(R\) fails to yield \(W_t(B)\) only if a witness is a branch vertex, or some witness belongs to two distinct pairs. The same two exceptional triple counts as in Theorem U apply regardless of \(t\). So for \(h\ge3\), \(R\) has \(o(n^h)\) copies of \(B\), and the graph removal lemma deletes \(o(n^2)\) edges to make it \(K_h\)-free. For \(h=2\) the graph \(R\) is already edgeless. The weights have square sum \(O_{B,t}(n^2)\), so the removed weight is \(o(n^2)\). Apply the weighted partition lemma of Theorem U, restoring the removed weight afterward. Given any fixed \(\epsilon>0\), this gives a bounded partition \(P_i\) for which \(\sum_i\sqrt{W_i}\le\epsilon n+o(n)\), now with \(W_i=\sum_{\{u,v\}\subseteq P_i}(c(u,v)-(t-1))_+\). With the same notation for \(d_i,D_i\), the second moment becomes
\[
 \sum_v d_i(v)^2\le (t-1)|P_i|^2+2W_i+D_i .
\]
By Cauchy and \(\sqrt{a+b+c}\le\sqrt a+\sqrt b+\sqrt c\), summing over \(i\) gives \(2e(G)\le(\sqrt{t-1}+\sqrt2\,\epsilon+o(1))n^{3/2}\). Let \(\epsilon\) decrease to zero. This argument includes \(t=1\).

For a general \(F\) as in the statement, the vertices of degree two on \(D\) define a graph \(B\) of distinct neighbor pairs on \(A\). After removing vertices of degree at most one on \(D\), the remaining graph is a subgraph of \(W_t(B)\). The removed vertices can be restored as leaves or isolated vertices at a cost of \(O_F(n)\) in the upper bound by Lemma 1. If \(t=0\), the original graph is a forest and has extremal number \(O_F(n)\). For \(t\ge2\), \(F\) contains \(K_{2,t}\), so Füredi's asymptotic for \(\operatorname{ex}(n;K_{2,t})\) gives the matching lower bound. \(\square\)

### A higher-degree extension for partite hypergraph cores

For \(r\ge2\), let \(B\) be a fixed \(r\)-partite \(r\)-uniform hypergraph with an edge. Replace each edge \(E\) by \(t\) distinct new vertices joined to every vertex of \(E\), using different vertices for different edges. For the resulting bipartite graph \(F\) and every fixed \(t\ge1\),
\[
 \operatorname{ex}(n;F)\le \left(\frac{(t-1)^{1/r}}{2}+o(1)\right)n^{2-1/r}.
\]
Indeed define codegree \(c(U)\) for \(r\)-sets \(U\), and use the same heavy threshold \(h+t e(B)\). The heavy \(r\)-graph excludes the complete \(r\)-graph on \(h\) vertices by the greedy embedding. Its induced density on sufficiently large subsets is bounded below one, by averaging over the \(h\)-subsets. Counting ordered opposite \(r\)-sets of \(K_{r,r}\), with the first set heavy, gives \(\sum_U\binom{c(U)}r=O(n^r)\) as above. This implies both \(\sum_U c(U)^r=O(n^r)\) and \(\sum_v d(v)^r=O(n^r)\). Delete the edges at vertices of degree greater than \(n^{1-1/(2r)}\), losing \(o(n^{2-1/r})\) by the degree moment.

Let \(R\) consist of all \(r\)-sets of codegree at least \(t\) after the deletion. An obstructed branch embedding either contains \(r+1\) branch vertices with a common neighbor, or contains a branch vertex adjacent to \(r\) other branch vertices. The former configurations have count at most \(\sum_v d(v)^{r+1}=o(n^{r+1})\), and the latter have count \(O(\sum_v d(v)^r)=O(n^r)\). Hence \(R\) has \(o(n^{v(B)})\) copies of \(B\), with the case \(v(B)=r\) immediate. Since \(B\) is \(r\)-partite, positive \(r\)-graph density would give \(\Omega(n^{v(B)})\) copies by the complete-partite hypergraph bound and averaging on fixed-size subsets. Thus \(R\) has \(o(n^r)\) edges. By the codegree moment and Hölder, its total codegree is \(o(n^r)\). The other \(r\)-sets contribute at most \((t-1)\binom nr\). A last use of convexity in \(\sum_v\binom{d(v)}r=\sum_U c(U)\) gives the bound. \(\square\)

## Theorem W. The fourteen-to-fifteen step on eleven vertices

For positive integers \(a,b\), define \(T_{a,b}\) as follows. Start with a two-edge path \(y x z\). Give \(y\) a set of \(a\) additional neighbors and \(z\) a disjoint set of \(b\) additional neighbors. Join each cross pair of these two sets by a path of length two, using \(ab\) new internal vertices. Then
\[
 \operatorname{ex}(n;T_{a,b})=o(n^{3/2}).
\]
The graph \(T_{2,2}\) has eleven vertices and fourteen edges. Every bipartite graph on eleven vertices with fifteen edges contains \(C_4\). Consequently
\[
 f(n;11,14)=o(f(n;11,15)).
\]

### Codegree moments

Let \(G\) be a \(T_{a,b}\)-free graph. A pair is heavy if its codegree exceeds \(K_0=a+b+ab+3\). For any heavy pair \(y,z\) let \(S=N(y)\cap N(z)\). The graph on \(S\) whose edges are heavy pairs is \(K_{a,b}\)-free. If it contained \(K_{a,b}\), take its two parts as the additional neighbors of \(y,z\), take \(x\) as another vertex of \(S\), and fill all \(ab\) paths greedily from the heavy codegrees. Thus for a heavy sender \(\{y,z\}\) of codegree \(s\), at most \(o(s^2)\) of the pairs in its common neighborhood are heavy, uniformly as \(s\to\infty\). In particular this number is at most \(\tfrac12\binom s2+C_{a,b}\). For a nonheavy sender it is \(O_{a,b}(1)\). Counting incidences from all senders to heavy opposite pairs of four-cycles gives
\[
 \sum_{\{u,v\}\,\mathrm{heavy}}\binom{c(u,v)}2
 \le \frac12\sum_{\{u,v\}\,\mathrm{heavy}}\binom{c(u,v)}2+O_{a,b}(n^2).
\]
Thus \(\sum_{u<v}c(u,v)^2=O_{a,b}(n^2)\), and \(\sum_v d(v)^2=O_{a,b}(n^2)\) by counting wedges.

### Using six-cycles to find a dense graph on two neighborhoods

Suppose there are such graphs \(G\) with \(e(G)\ge\epsilon n^{3/2}\) for a fixed \(\epsilon>0\) and arbitrarily large \(n\). Pass to a bipartite subgraph keeping at least half the edges. Now delete the edges incident to vertices with degree greater than \(C\sqrt n\), losing at most \(\sum_v d(v)^2/(C\sqrt n)\). Choose \(C\) large enough that the loss is at most \(\epsilon n^{3/2}/8\). Next delete the edges at vertices \(u\) with \(\sum_{v\ne u}c(u,v)^2>C'n\). The moment bound limits their count to \(O_{a,b}(n/C')\), so by the new maximum degree, this loss is at most \(\epsilon n^{3/2}/8\) for a sufficiently large fixed \(C'\). With \(c(u,u)=d(u)\), the resulting graph satisfies
\[
 e(G)\ge\frac{\epsilon}{4}n^{3/2},\qquad
 \max_u d(u)\le C\sqrt n,\qquad
 \max_u\sum_v c(u,v)^2\le (C'+C^2)n.
\]
Write \(A\) for its adjacency matrix. It has at least \((2e(G)/n)^6=\Omega_\epsilon(n^3)\) closed walks of length six, by \(\operatorname{tr} A^6\ge\lambda_{\max}(A)^6\). Walks with a repeated vertex have a repetition at cyclic distance two, since there are no loops and the graph is bipartite. Their number is at most \(6\max_u d(u)\operatorname{tr} A^4=O(n^{5/2})\). Here \(\operatorname{tr} A^4=\sum_{u,v}c(u,v)^2=O(n^2)\).

For fixed distinct endpoints \(u,v\), the number of length-four walks between them is \(\sum_w c(u,w)c(v,w)=O(n)\) by Cauchy and the row square-sum bound. The number of closed walks of length six with some distance-two pair having codegree greater than \(K\) is therefore at most
\[
 O(n)\sum_{\substack{u\ne v\\c(u,v)>K}}c(u,v)=O(n^3/K).
\]
Choose a sufficiently large fixed \(K\). This leaves \(\Omega(n^3)\) oriented six-cycles \((y,x,z,c,w,d)\) in which every distance-two pair has codegree at most \(K\). Reverse or rotate cycles if needed so that \(y,z,w\) lie in the same fixed part. There are \(O(n^2)\) possibilities for \((y,x,z)\), by the maximum-degree bound. Thus one triple has \(\Omega(n)\) six-cycles of this form.

For that triple, build a bipartite auxiliary graph on two copies of \(N(y)\setminus\{x\}\) and \(N(z)\setminus\{x\}\), with an edge \(dc\) for each pair occurring in one of the retained cycles. Each pair accounts for at most \(K\) cycles because \(c(d,c)\le K\). Thus there are \(\Omega(n)\) distinct edges. Partition the underlying vertices into two classes and restrict the sides of the auxiliary graph to different classes. By a random partition one can keep at least a quarter of its edges, and now the two sides are disjoint. They each have sizes between a positive constant times \(\sqrt n\) and \(C\sqrt n\).

Choose for each retained auxiliary edge one six-cycle witness \(w\), so its endpoints lie in \(N(w)\) and \(c(y,w),c(z,w)\le K\). A fixed \(w\) can label at most \(K^2\) edges. The number of unordered pairs of auxiliary edges carrying the same label is therefore \(O(n)\). Since the auxiliary graph has positive density and two sides of order \(\sqrt n\), it has \(\Omega(n^{(a+b)/2})\) copies of \(K_{a,b}\) with its specified parts, by the bipartite complete-graph bound and averaging on constant-sized subsets. Two distinct edges cover at least three vertices. Hence at most \(O(n\cdot n^{(a+b-3)/2})\) of these copies have a repeated label, with no repetition possible when \(ab=1\). Some copy has pairwise distinct labels, all different from \(y,z\). Its vertices and labels, together with the path \(y x z\), form \(T_{a,b}\). This contradicts the assumption and proves the bound.

For the eleven-vertex comparison, if the smaller part has size \(s\le5\), the sum of \(\binom{d(v)}2\) over the larger part is at most \(\binom s2\) in a \(C_4\)-free graph. At fifteen edges the minimum in each possible split exceeds this. For \(s=5\) it is \(3\binom32+3\binom22=12>10\), for \(s=4\) it is \(\binom32+6\binom22=9>6\), and for \(s=2,3\) the same balancing bound gives at least six, more than \(\binom s2\). The split \(1+10\) cannot have fifteen edges. The \(C_4\)-free polarity construction therefore supplies a lower bound \((1/2-o(1))n^{3/2}\) at fifteen edges, as does the bipartite host for any nonbipartite forbidden pattern. This proves the strict step. \(\square\)

For ten vertices there is also a strict step \(12\to13\). The simple one-subdivision of \(K_4\) has ten vertices and twelve edges, and Theorem V at \(t=1\) bounds its Turán number by \(o(n^{3/2})\). At thirteen edges every bipartite ten-vertex pattern contains \(C_4\), as in Theorem U.

### Multiple paths between the two sets of leaves

Let \(T_{a,b}^{(t)}\) be the same pattern with \(t\) internally disjoint paths of length two between each pair of leaves in opposite sets. For \(t\ge2\),
\[
 \operatorname{ex}(n;T_{a,b}^{(t)})=
 \left(\frac{\sqrt{t-1}}{2}+o(1)\right)n^{3/2}.
\]
The lower bound is supplied by \(K_{2,t}\) as a subgraph. For the upper bound use the codegree-moment argument of Theorem W with \(K_0=a+b+tab+3\), so that each greedy choice can supply all \(t\) fresh witnesses. Suppose a sequence of forbidden-pattern-free graphs has \(2e(G)/n^{3/2}\ge\sqrt{t-1}+\epsilon\) for some fixed \(\epsilon>0\). Apply the degree and codegree row-moment trimming of Theorem W directly to \(G\), without a bipartite cut. Choose the constants so that the remaining average degree \(d\) is at least \((\sqrt{t-1}+\epsilon/2)\sqrt n\). Write \(\lambda_i\) for the adjacency eigenvalues, \(u_i\) for an orthonormal eigenbasis, and \(\mu_i=(\mathbf 1^{\mathsf T}u_i)^2/n\). These \(\mu_i\) sum to one and \(\sum_i\mu_i\lambda_i=d\). The moment inequality \(\sum_i\mu_i\lambda_i^6\ge(\sum_i\mu_i\lambda_i^4)(\sum_i\mu_i\lambda_i^2)\) follows by taking the covariance of two increasing functions of \(|\lambda_i|\), and \(\sum_i\mu_i\lambda_i^2\ge d^2\). Thus
\[
 \operatorname{tr} A^6
  \ge \sum_i\mu_i\lambda_i^6
  \ge \frac{d^2}{n}\,\mathbf 1^{\mathsf T}A^4\mathbf 1.
\]
The total number of four-walks, \(\mathbf 1^{\mathsf T}A^4\mathbf 1\), is at least \(nd^4=\Omega(n^3)\) by Jensen. For the designated closing pair \(\{d_0,c_0\}\) in a walk \(y,x,z,c_0,w,d_0,y\), the walks with \(c(d_0,c_0)\le t-1\) number at most \((t-1)\mathbf 1^{\mathsf T}A^4\mathbf 1\). Therefore \(\Omega(n^3)\) of the closed walks have \(c(d_0,c_0)\ge t\). The degree and moment bounds show that at most \(O(n^{5/2})\) walks have a repetition at distance two, as above. A repetition at distance three gives at most \(3\sum_v((A^3)_{vv})^2\) walks. Since \((A^3)_{vv}\le (A^2)_{vv}^{1/2}(A^4)_{vv}^{1/2}=O(n^{3/4})\) by the maximum degree and the row-moment bound, and \(\operatorname{tr}A^3\le\sqrt{2e(G)\operatorname{tr}A^4}=O(n^{7/4})\), that count is \(O(n^{5/2})\) as well.

By the four-walk bound in Theorem W, restricting to \(t\le c(d_0,c_0)\le L\) still leaves \(\Omega(n^3)\) walks for a sufficiently large fixed \(L\). Hence there are \(\Omega(n^3)\) tuples \((y,x,z,c_0,d_0)\) of distinct vertices after forgetting the closing witness \(w\). Discard tuples in which \(y,x\), or \(z\) is a common neighbor of \(c_0,d_0\), since each such tuple supplies a repeated closed walk and there are \(o(n^3)\) of those. Next discard tuples having even one witness \(w\) with \(c(y,w)>K\) or \(c(z,w)>K\). Each such tuple supplies a closed walk with a distance-two pair of codegree greater than \(K\), so their number is \(O(n^3/K)\). Choose \(K\) after \(L\) to keep \(\Omega(n^3)\) tuples.

As before some triple \((y,x,z)\) supports \(\Omega(n)\) distinct cross pairs. Designate \(t\) witnesses for every pair. Randomly assign every vertex outside the fixed triple to one of three classes. Keep an ordered cross pair when its endpoints are in the first and second classes respectively and its \(t\) witnesses are in the third class. A fraction at least \(3^{-(t+2)}\) survives for some assignment, by averaging, so the auxiliary graph still has positive density on two disjoint sets of order \(\sqrt n\). Each witness can be designated at at most \(K^2\) retained edges. The \(O(n)\) pairs of edges with a common witness label cannot meet every copy of \(K_{a,b}\), by the final count of Theorem W. A copy without a repeated witness supplies \(T_{a,b}^{(t)}\). \(\square\)

If the roots \(y,z\) are required to have \(u\) distinct shared vertices in place of the single \(x\), the same proof gives the upper coefficient \(\sqrt{u+t-2}/2\), which is sharp when either \(u=1<t\) or \(t=1<u\). Indeed, raise the fixed heavy threshold to allow all \(u\) shared vertices in the moment proof. In the six-walk count, also exclude walks with \(c(y,z)<u\), costing at most \((u-1)\mathbf 1^{\mathsf T}A^4\mathbf 1\). Remove the walks with \(c(y,z)>L\) by the same tail estimate. Instead of the single \(x\), designate \(u\) distinct witnesses for each root pair, dropping tuples where any witness is a leaf or a cross witness. Each such tuple would supply a repeated six-walk, so the error is lower order. More explicitly, first discard any quadruple \((y,z,c_0,d_0)\) for which the two witness sets intersect, a witness equals an endpoint, or a cross witness has codegree greater than \(K\) with a root. Each discarded quadruple has a witnessing closed walk of length six with a repetition or an over-threshold distance-two pair. With \(u\le c(y,z)\le L\) and \(t\le c(d_0,c_0)\le L\), each quadruple contributes at most \(L^2\) original walks. Choose \(L\) first and then \(K\) large enough that the surviving quadruples still number \(\Omega(n^3)\). Some ordered root pair supports \(\Omega(n)\) such cross pairs. For those cross pairs all designated shared vertices of \(y,z\) are available and avoid the other vertices. Proceed as above. For example, \(a=b=2,u=2,t=1\) gives \(f(n;12,16)\le(1/2+o(1))n^{3/2}\).

### A power saving with one path per pair

The first bound in Theorem W can be strengthened to
\[
 \operatorname{ex}(n;T_{a,b})=O_{a,b}(n^{3/2-\xi}),\qquad
 \xi=\frac{1}{1000(ab+a+b+1)}.
\]
Suppose the host has at least \(n^{3/2-\xi}\) edges. As before use a bipartite cut, then trim to maximum degree \(n^{1/2+\xi}\) and maximum row square sum \(O(n^{1+2\xi})\), using sufficiently large constant factors in the two thresholds. The two trimmings together can lose at most a quarter of the original edges by the moment bound, leaving a constant times \(n^{3/2-\xi}\) edges. There are \(\Omega(n^{3-6\xi})\) closed six-walks, and the \(O(n^{5/2+\xi})\) repeated walks are lower order. With \(K=n^{9\xi}\), the walk count with an over-threshold distance-two pair is \(O(n^{3+2\xi}/K)=O(n^{3-7\xi})\). As each auxiliary edge supplies at most \(K\) walks for a fixed root triple, and there are \(O(n^{2+2\xi})\) root triples, some auxiliary graph has \(\Omega(n^{1-17\xi})\) edges, also after making the sides disjoint. Its side sizes are each \(\Omega(n^{1/2-18\xi})\) and \(O(n^{1/2+\xi})\), and its density is \(\Omega(n^{-19\xi})\).

In such a bipartite graph with side sizes \(A_0,B_0\) and edge density \(p\), convexity applied first to common neighborhoods of \(a\)-sets and then to their degrees gives \(\Omega(p^{ab}A_0^a B_0^b)\) copies of \(K_{a,b}\), as \(pA_0\) and \(p^a B_0\) both tend to infinity. This counts at least a constant times \(n^{(a+b)/2-(19ab+18a+18b)\xi}\) copies. The number of pairs of edges with a common witness is at most \(K^2\) times the edge count, hence \(O(n^{1+20\xi})\). The number of copies using such pairs is at most \(O(n^{(a+b-1)/2+(a+b+17)\xi})\) when \(ab>1\), since each pair specifies at least three vertices. The choice of \(\xi\) makes the first exponent strictly larger. The same construction of \(T_{a,b}\) now gives a contradiction for large \(n\). \(\square\)

## Theorem X. Forbidding both fourteen-edge deletions of the fifteen-edge pattern

Let \(F=K_{4,4}-M_2\) and \(F'=K_{4,4}-S_2\), where \(S_2\) consists of two incident edges. Then the joint extremal number satisfies
\[
 \operatorname{ex}(n;\{F,F'\})\le \tfrac12 n^{5/3}+O(n^{4/3}),
 \qquad
 \operatorname{ex}(n;\{F,F'\})=(\tfrac12+o(1))n^{5/3}.
\]
In particular the two deletion types together have Brown's leading coefficient. This is an upper bound for the joint extremal number of the two patterns.

**Proof.** In a graph avoiding both, let \(S\) be the common neighborhood of a triple \(A\) with \(|S|\ge5\). Every vertex outside \(A\) has at most one neighbor in \(S\), since two such neighbors together with two more vertices of \(S\) would give \(F'\). Even if the outside vertex lies in \(S\), there are enough choices to keep all vertices distinct. Thus every pair in \(S\) has codegree exactly three, with \(A\) as its common neighborhood. Over all such triples this gives
\[
 \sum_{A:\, c(A)\ge5}\binom{c(A)}2\le\binom n2.
\]

Prune vertices of degree less than \(n^{2/3}/4\) successively, with this threshold fixed at the original order \(n\), and let the remaining graph have \(N\) vertices. If it is nonempty then each such \(S\) satisfies \(|S|n^{2/3}/4\le 3|S|+N\), by the same neighborhood restriction. Hence \(|S|=O(n^{1/3})\). The number of \(K_{3,3}\) copies in the remaining graph with at least one triple side of codegree at least five is at most \(\sum_{A:c(A)\ge5}\binom{c(A)}3=O(n^{7/3})\). Theorem Q's four-cycle extension argument bounds the other copies by \(O(C_4)=O(N^{8/3})\). Thus in its notation \(\sum_v t_v=O(n^{8/3})\).

In the pointwise argument of Theorem Q, use \((d(v)^3+6t_v)^{1/3}\le d(v)+2t_v/d(v)^2\) before summing. If \(m_0\) is the remaining edge count, then
\[
 \frac{(2m_0)^2}{N}-2m_0
 \le 2m_0 N^{2/3}+2N^2+2N^{2/3}\sum_v\frac{t_v}{d(v)^2}
 \le 2m_0 N^{2/3}+O(n^2).
\]
The error can be retained as \(O(N^2)\): in the \(K_{3,3}\) count use \(\sum_{A:c(A)\ge5}\binom{c(A)}2\le\binom N2\) and \(c(A)=O(N/n^{2/3})\) for \(c(A)\ge5\), so \(\sum_v t_v=O(N^{8/3})\). Then \(N^{2/3}\sum_v t_v/d(v)^2=O(N^2)\) because \(N\le n\). Solving the quadratic gives \(m_0\le\tfrac12 N^{5/3}+O(N^{4/3})\), with the same assertion immediate for the empty remainder. The lost edges number at most \((n-N)n^{2/3}/4\), which is absorbed by \(\tfrac12(n^{5/3}-N^{5/3})\). For the matching leading lower coefficient, Brown's graphs avoid both patterns since both contain \(K_{3,3}\). \(\square\)

## A lower bound with a second term for \(K_{4,4}-e\)

For every prime power \(q>5\), at \(n=q^3\) there is a \(K_{4,4}-e\)-free graph with
\[
 \frac12 q^5+\frac12 q^4-\frac32 q^3+\frac32 q^2-q
\]
edges. In particular the construction gives a positive term of order \(n^{4/3}\) beyond \(n^{5/3}/2\) at those orders.

Work on \(\mathbb F_q^2\times\mathbb F_{q^2}\) with quadratic form \(Q(a,b,z)=ab-\mathrm{N}(z)\) and its symmetric polar form
\[
 B((a,b,z),(a',b',z'))=ab'+a'b-\mathrm{Tr}(z(z')^q).
\]
Here \(\mathrm N,\mathrm{Tr}\) are the norm and trace to \(\mathbb F_q\). Start with \(U_0=\{x\ne0:Q(x)=0\}\), and join distinct vertices when \(B(x,y)=1\). Its isotropic directions are \(u=(1,0,0)\) and \((\mathrm{N}(w),1,w)\) for \(w\in\mathbb F_{q^2}\). Distinct such directions have nonzero pairing, since the pairing of two normalized directions indexed by \(w,w'\) is \(\mathrm N(w-w')\). Thus there are \(q^2+1\) directions and each vertex of \(U_0\) has exactly one neighbor in each other direction, for degree \(q^2\). An affine line avoiding the origin meets \(U_0\) in at most two points. Otherwise the quadratic vanishes on the line and two of its points would be distinct isotropic directions with zero pairing.

Let \(\xi\in\mathbb F_q^\times\) satisfy \(\xi\ne\pm1\) and \(\xi+\xi^{-1}\ne0\). Such a choice exists since at most four nonzero values are excluded. Put \(s=-1/(\xi+\xi^{-1})\), and take \(D\) to consist of \(q^2-q+1\) points from
\[
 \{(a,0,z):a\in\mathbb F_q,\ \mathrm N(z)=s\}.
\]
There are \(q(q+1)\) choices before restricting. Use the same rule \(B(x,y)=1\) on all of \(U_0\cup D\). There are no edges within \(D\). Indeed \(B((a,0,z),(a',0,z'))=1\) would give \(-s(\lambda+\lambda^{-1})=1\) for \(\lambda=z'/z\), which has norm one. The equation has roots \(\xi,\xi^{-1}\), neither of which has norm one, since the norm on \(\mathbb F_q^\times\) is the square. Each point of \(D\) has \(q^2-q\) neighbors in \(U_0\). The direction \(u\) is orthogonal to it, and among the other directions indexed by \(w\), exactly \(q\) have zero pairing by the nonzero linear trace equation \(a-\mathrm{Tr}(zw^q)=0\). Every remaining direction supplies one neighbor.

It remains to exclude \(K_{4,4}-e\). Let \(W=\{(a,0,z)\}\). An affine line avoiding the origin and containing four points of \(U_0\cup D\) must be contained in \(W\), since a line outside \(W\) meets \(D\) at most once and \(U_0\) at most twice. A line in \(W\) not parallel to \(u\) projects injectively to a line in its \(z\)-coordinate. The norm prescription gives at most two \(D\) points on it, and \(U_0\cap W=\mathbb F_q^\times u\) gives at most one other point. Consequently any line avoiding zero with four selected points is in \(W\) and parallel to \(u\). No point of \(U_0\) is adjacent to two distinct points of such a line: it would pair to zero with \(u\), putting it in \(\mathbb F_q^\times u\), where the pairing with \(W\) vanishes.

In a putative \(K_{4,4}-e\), take its \(K_{3,3}\) on the six vertices of degree four. One triple is collinear. Indeed, if one triple is affinely independent, its common neighbors for the equation \(B=1\) are contained in an affine line, or are empty. This follows by imposing the two independent difference equations and the equation with right side one, which is independent of them whenever the system is consistent. The collinear triple lies on a line avoiding zero and contains a vertex of \(D\). Thus the opposite four vertices all belong to \(U_0\), because all four are adjacent to that \(D\) vertex. Their three degree-four vertices cannot be collinear, since a collinear triple avoiding the origin requires a vertex of \(D\). Their dual line therefore contains the four vertices on the first side, and is a line of the kind just excluded. This proves the avoidance property. Finally \(U_0\) has \((q^2+1)(q-1)\) vertices. Adding \(D\) gives order \(q^3\), and the degree counts above give the claimed edge count. \(\square\)

## Adding edges inside the scalar fibers of the elliptic cone

Let \(q>3\) be an odd prime power with \(-3\) a square in \(\mathbb F_q\), for example a prime \(q\equiv1\pmod3\). Take the elliptic cone \(U_0\) and original relation \(B=1\) from the preceding construction, with \(n_0=(q^2+1)(q-1)\). Inside each nonzero scalar fiber add any \(K_{4,4}-e\)-free graph. The resulting graph is still \(K_{4,4}-e\)-free. Conversely, adding even one edge inside a fiber creates \(K_{4,4}-M_2\). In particular, the following lower bound holds at these orders:
\[
 \operatorname{ex}(n_0,K_{4,4}-e)
 \ge \frac12 q^2n_0+(q^2+1)\operatorname{ex}(q-1,K_{4,4}-e).
\]

**Avoiding the fifteen-edge pattern.** Every vertex has at most one neighbor in any other scalar fiber. If two rows of an occurrence of \(K_{4,4}-e\) lie in the same fiber, at least three of their common columns must belong to that fiber. Every row is adjacent to at least two of those columns, so all rows are in the fiber, then so are all columns. The same holds with rows and columns exchanged. Thus an occurrence spanning several fibers uses at most one row and one column in each, and its added edges form a matching. At least two edges of that matching are needed, because the old relation is \(K_{3,3}\)-free and deleting any one edge from \(K_{4,4}-e\) leaves a \(K_{3,3}\).

Write matched rows as \(x_i\) and matched columns as \(a_i x_i\), with \(a_i\ne0,1\). If both cross edges between two matched pairs are required, they are old edges. Symmetry of \(B\) gives \(a_i=a_j\) and \(B(x_i,x_j)=1/a_i\). No four nonzero isotropic vectors have all pairings equal to the same nonzero \(L\). Their Gram matrix would be \(L(J-I)\) with nonzero square determinant \(-3L^4\), whereas the ambient elliptic form has nonsquare determinant. The nonsingular Gram matrix would make the four vectors a basis, which is impossible by the change-of-basis formula for determinants.

If there are exactly two added edges, both must have full rows and full columns in the occurrence. For example, if an added edge uses the deficient row, choose the three full rows and three columns avoiding the other added edge, obtaining an old \(K_{3,3}\). The case of an added edge using the deficient column is symmetric. Thus the two ratios coincide, say with value \(a\), and both cross edges between the pairs are present. Let \(x\) be the remaining full row, and \(y\) the remaining full column. The four vectors \(x_1,x_2,x,y/a\) have all pairings \(1/a\), a contradiction.

If there are at least three added edges, the pairs with both required cross edges form a complete graph on the matched pairs with at most one edge removed. This is connected, so all ratios are equal to \(a\). Even across the possible exception, at least one of its cross edges is required, and it gives the same pairing \(1/a\) of its matched rows. Four matched pairs contradict the Gram condition immediately. With three matched pairs, at least one unmatched vertex is adjacent to all three matched vertices of the opposite side. If the unmatched row fails this condition, it is the deficient row and the deficient column is matched, so the unmatched column is full. The unmatched row, or the unmatched column divided by \(a\), now gives the fourth isotropic vector with all pairings \(1/a\). This excludes the occurrence.

**Creating the fourteen-edge pattern.** Fix full row \(x_0=(1,0,0)\) and full column \(y_0=(0,1,0)\). For \(i=1,2,3\) choose nonzero points \(u_i\) of the affine plane \(\mathbb F_{q^2}\), forming a noncollinear triangle whose side lines avoid zero. Put \(w_i=u_i/\mathrm N(u_i)\) and \(x_i=(1,\mathrm N(w_i),w_i)\). The side line opposite \(u_j\) has an equation \(\mathrm{Tr}(u z_j^q)=\mathrm N(z_j)\) for a unique nonzero \(z_j\), obtained by scaling a normal to its nonzero constant term. Use \(y_j=(\mathrm N(z_j),1,z_j)\). Then
\[
 B(x_i,y_j)=1+\mathrm N(w_i)\bigl(\mathrm N(z_j)-\mathrm{Tr}(u_i z_j^q)\bigr),
\]
so the old cross edges among these three rows and columns are exactly those off the diagonal. Each of them also has the required edge to the opposite root \(x_0\) or \(y_0\).

To realize a specified ratio \(a\ne0,1\), choose \(u_1\) of norm \(a\) and let \(u_2,u_3\) be distinct points of the line \(\mathrm{Tr}(u u_1^q)=\mathrm N(u_1)\), avoiding \(u_1/2\) and the at most two points of norm one. These exclusions ensure that the other side lines avoid zero and that all eight vertices are distinct. In particular an off-diagonal coincident row and column is excluded by their pairing one, and a diagonal coincidence requires the associated \(u_i\) to have norm one. Now \(z_1=u_1\), so \(y_1=a x_1\). Any given nonzero isotropic vector can be sent to any other by an isometry. Explicitly, if its second coordinate \(b\) is nonzero, the isometry \((a',b,z)\mapsto(a'-\mathrm{Tr}(z c^q)+b\mathrm N(c),b,z-bc)\) with \(c=z/b\) sends it to \((0,b,0)\). Rescale the two hyperbolic coordinates inversely, using a swap first if \(b=0\). Thus the indicated diagonal pair can be any specified added edge of ratio \(a\). Filling it leaves two disjoint missing edges in the cross block, giving \(K_{4,4}-M_2\). \(\square\)

## Arbitrary edge additions to the full elliptic cone

Let \(q\) grow through odd prime powers. Put \(U_0=\{v\ne0:Q(v)=0\}\) for the elliptic form above, and keep all the old edges \(B(x,y)=1\). If adding a set \(M\) of edges gives a \(K_{4,4}-e\)-free graph, then
\[
 |M|=O(q^4\log q)=o(|U_0|^{5/3}).
\]
If there is a single fixed \(\tau\ne0,1\) such that all added edges satisfy \(B(x,y)=\tau\), the bound is \(O(q^4)\), uniformly in \(\tau\). Thus no extension retaining every old edge raises the leading coefficient.

### Two compatible added edges

Suppose \(xy,uv\) are two added edges with \(B(x,y)=\tau\ne1\), \(B(u,v)=\sigma\ne1\) and \(B(x,v)=B(u,y)=1\). Assume the four vectors are linearly independent. Write \(\alpha=B(x,u)\), \(\beta=B(y,v)\), both nonzero by ellipticity. We show that the old graph together with these two added edges contains \(K_{4,4}-e\) for all sufficiently large \(q\), unless
\[
 \sigma=\tau,\qquad \alpha\beta=1-\tau.
 \tag{1}
\]

Let \(R=N(y)\cap N(v)\), \(C=N(x)\cap N(u)\), where \(N\) refers to old edges. Each is the affine part of a smooth conic with \(q+1\) points and no rational point at infinity. For instance the projective conic for \(R\) is \(Q=0\) on \(E=(y-v)^\perp\), with affine chart \(t=B(a,y)=B(a,v)=1\). Its two points at infinity lie in the anisotropic plane \(\langle y,v\rangle^\perp\). The old bipartite adjacency between \(R,C\) has degree at most two on either side, because an affine line avoiding zero meets the elliptic cone at most twice. A constraint \(B(a,b)=1\) can only be constant on the plane giving \(C\) if \(a\) is in \(\langle x,u\rangle\). No such \(a\) lies in \(R\), since its isotropic directions would have to be multiples of \(x\) or \(u\), and \(\tau,\sigma\ne1\). The corresponding constant case on \(R\) is excluded in the same way.

For \(a\in R\), put \(X=B(a,x)\), \(U=B(a,u)\). To have two neighbors in \(C\), it suffices that
\[
 \chi\bigl((\alpha-X-U)^2-4XU\bigr)=-1 ,
 \tag{2}
\]
where \(\chi\) is the quadratic character of \(\mathbb F_q\). Indeed \(b=(x+u)/\alpha+b_\perp\) with \(Q(b_\perp)=-1/\alpha\) in the anisotropic plane \(\langle x,u\rangle^\perp\). The new constraint there is \(B(a_\perp,b_\perp)=1-(X+U)/\alpha\), and \(Q(a_\perp)=-XU/\alpha\). In an anisotropic binary quadratic form, requiring the pairing with \(a_\perp\ne0\) to equal \(s\) leaves a line whose intersection with the level \(Q(b_\perp)=-1/\alpha\) has two points when \(s^2+4Q(a_\perp)/\alpha\) has quadratic character \(-1\). To see the sign, split \(b_\perp\) into its multiple of \(a_\perp\) with coefficient \(s/(2Q(a_\perp))\), and its component in the orthogonal line. The product of the quadratic coefficients for the two orthogonal directions has negative quadratic character after multiplication by \(-1\), by anisotropy. Multiplying the discriminant by the square \(\alpha^2\) gives (2).

The homogeneous discriminant on \(E\) is \(D=(\alpha t-X-U)^2-4XU\). In the coordinates \((t,X,U)\) it is nonzero at both points at infinity of the projective conic \(R\), since its sole projective zero on \(t=0\) is rational. Unless \(D/t^2\) is a square in the function field of that conic over \(\overline{\mathbb F}_q\), the Weil character-sum bound shows that \(q/2+O(\sqrt q)\) of its affine points satisfy (2). Here one can parametrize the smooth conic by \(\mathbf P^1\) over \(\mathbb F_q\), substituting homogeneous quadratics for \((t,X,U)\). The character sum is then that of a nonsquare polynomial of degree at most four, since the denominator is a square.

If \(D/t^2\) is a square, a square root has poles of order at most one at the two points at infinity and is regular elsewhere. On a smooth projective conic these functions have dimension three, and are spanned by \(1,X/t,U/t\). Thus \(D-\ell^2\) must be a multiple of the conic equation for some homogeneous linear form \(\ell\). In matrix notation this requires \(M_E-\lambda D^{-1}\) to have rank at most one for some \(\lambda\ne0\), where \(M_E\) is the inverse Gram matrix of the polar form on \(E\). This follows by multiplying the corresponding rank-one difference on the left and right by the invertible inverse matrices. The three coordinate functionals are represented by the projections onto \(E\) of \(y,x,u\). Their pairings give
\[
 M_E=\begin{pmatrix}
 \beta/2&(\tau+1)/2&(1+\sigma)/2\\
 (\tau+1)/2&(\tau-1)^2/(2\beta)&\alpha+(\tau-1)(1-\sigma)/(2\beta)\\
 (1+\sigma)/2&\alpha+(\tau-1)(1-\sigma)/(2\beta)&(1-\sigma)^2/(2\beta)
 \end{pmatrix},
 \qquad
 D^{-1}=\begin{pmatrix}
 0&-1/(2\alpha)&-1/(2\alpha)\\
 -1/(2\alpha)&0&-1/2\\
 -1/(2\alpha)&-1/2&0
 \end{pmatrix}.
\]
All diagonal entries of \(M_E-\lambda D^{-1}\) are nonzero. Rank one forces its off-diagonal entries in positions \((1,2),(1,3),(2,3)\) to be
\[
 \epsilon(\tau-1)/2,\quad \eta(1-\sigma)/2,\quad
 \epsilon\eta(\tau-1)(1-\sigma)/(2\beta)
\]
for \(\epsilon,\eta\in\{1,-1\}\). The first two equations give
\[
 \lambda/\alpha=\epsilon(\tau-1)-(\tau+1)=\eta(1-\sigma)-(1+\sigma).
\]
When \((\epsilon,\eta)=(1,1)\) or \((-1,-1)\) they force \(\sigma=1\) or \(\tau=1\). For \((1,-1)\) they give \(\lambda=-2\alpha\) and contradict the third equation, since \((\tau-1)(1-\sigma)\ne0\). For \((-1,1)\) they give \(\sigma=\tau\), \(\lambda=-2\alpha\tau\), and the third equation gives \(\alpha\beta=1-\tau\). This proves that the square case requires (1).

Outside (1) there are \(\Omega(q)\) vertices of degree two in \(R\). All but at most four vertices in \(C\) that have a neighbor in \(R\) also have degree two: otherwise the line is tangent, and the symmetric quadratic discriminant vanishes. It has at most four zeros on the conic, by the same nonvanishing at infinity. There is at most one vector in \(R\cap C\), since the four roots form a basis. Exclude this vector and its at most four neighbors in the two conics. We may choose an old edge \(ab\) with \(a\in R,b\in C\), both of degree two, such that neither its endpoints nor their other neighbors lie in \(R\cap C\). Let \(c\in R\) be the other neighbor of \(b\) and \(d\in C\) the other neighbor of \(a\). All four are distinct from one another and from \(x,u,y,v\). The rows \(x,u,a,c\) and columns \(y,v,b,d\) give the desired graph, with \(cd\) the only potentially missing edge.

### The case of three-dimensional span

Discard the \(O(q^4)\) possible added edges within scalar directions. Thus \(\tau,\sigma\ne0,1\). Fix an ordered added edge \(xy\) and choose \(u\in N(y)\). If \(u\) is proportional to \(x\), it is determined by \(B(u,y)=1\). If \(v\) is proportional to \(y\), it is determined by \(B(x,v)=1\). These cases give \(O(q^2)\) compatible pairs for the fixed \(xy\). Otherwise \(x,u,y\) are independent: the only isotropic directions of the hyperbolic plane \(\langle x,u\rangle\) are those of \(x,u\), and \(B(x,y)=\tau\ne0\), \(B(u,y)=1\). In the rank-three case write
\[
 y=(x+\tau u)/\alpha+w,\qquad
 v=(\sigma x+u)/\alpha+\kappa w ,
 \qquad w\perp x,u .
\]
Then \(Q(w)=-\tau/\alpha\), \(\sigma=\tau\kappa^2\), and \(\beta=(1-\tau\kappa)^2/\alpha\ne0\). For each \(\kappa\) the vector \(v\) is determined.

For \(a\in R\), put \(s=B(a,x)/\alpha\), \(t=B(a,u)/\alpha\). The two defining pairings of \(R\) give
\[
 t=\kappa s+c_0,\qquad c_0=\frac{1-\kappa}{1-\tau\kappa}.
\]
For a fixed \(s\) the conic equation reduces to the choice of the component of \(a\) in the one-dimensional space \(\langle x,u,w\rangle^\perp\). Writing this component as \(rj\) for a fixed nonzero \(j\), the equation is
\[
 r^2=\frac{\alpha}{4\tau Q(j)}E(s),\qquad
 E(s)=(1-s-\tau t)^2-4\tau st .
\]
Indeed \(a=t x+s u+z w+rj\), with \(z=\alpha(\tau t+s-1)/(2\tau)\). The tangent discriminant (2), divided by \(\alpha^2\), is \(D_0(s)=(1-s-t)^2-4st\).

The polynomial \(E\) is quadratic with leading coefficient \((1-\tau\kappa)^2\) and discriminant \(16\tau\). If \(\kappa=1\), \(D_0=1-4s\); otherwise \(D_0\) is quadratic with leading coefficient \((1-\kappa)^2\) and discriminant \(16(\kappa^2\tau-\kappa^2+\kappa-1)/(\tau\kappa-1)\). This is nonzero outside at most two choices of \(\kappa\). For the two quadratics to be proportional, comparing their linear and leading coefficients requires
\[
 (1-\tau\kappa)^2(1+\kappa)+(1-\tau\kappa)(1-\kappa)^2
  -(1+\tau)(1-\kappa)^2=0 ,
\]
a cubic with nonzero leading coefficient \(\tau(\tau-1)\). Apart from these boundedly many choices, \(D_0,E,D_0E\) are all nonsquares over \(\overline{\mathbb F}_q\). The character-sum bound therefore gives \(q/4+O(\sqrt q)\) values of \(s\) for which \(D_0(s)\) is nonsquare and \(\alpha E(s)/(4\tau Q(j))\) is a nonzero square. This again gives \(\Omega(q)\) vertices of degree two in \(R\).

The at-most-two degree bound in the two conics still holds by the same constant-constraint exclusion. For tangencies from \(C\) to \(R\), the two pairing coordinates map the affine plane of \(C\) onto a line, since the four roots span a three-space and \(y,v\) do not lie in \(\langle x,u\rangle\). The symmetric discriminant is a nondegenerate parabola in these coordinates, so it has at most two zeros on the line. Each has at most two preimages on \(C\). Also \(R\cap C\) lies on an affine line avoiding zero, and has at most two vertices. The degree-two edge argument now gives \(K_{4,4}-e\) as before. Thus all but \(O(q^2)\) rank-three or proportional compatible pairs for each fixed \(xy\) create the forbidden graph.

### Counting compatible pairs

Write \(A\) for the old adjacency matrix, \(\nu=|U_0|\), and \(p=q^2/\nu\). Then \(A=pJ+Z\) with \(\|Z\|\le q\). Indeed, on functions constant in each scalar fiber, \(A\) acts as the complete graph on \(q^2+1\) directions. On a nontrivial multiplicative character \(\chi_0\) of the scalar, \(A\) exchanges the character and its inverse, via the matrix of inverse characters of the pairings of normalized directions. On the finite directions this matrix is convolution by the nontrivial multiplicative character \(\chi_0^{-1}\circ\mathrm N\) of \(\mathbb F_{q^2}\), extended by zero at zero. The eigenvalues on nontrivial additive characters have magnitude \(q\) by the Gauss sum identity. Its finite constant vector couples only to the remaining direction, giving singular values \(q\) on this two-dimensional space as well.

Partition the vertices by dyadic added degree after discarding edges within a scalar direction. For one such class of \(a\) vertices, with degrees in \((D/2,D]\), let \(P\) be the \(0,1\) matrix of added edges directed from vertices of the class to every possible endpoint. Write \(S\) for its number of ones. The number of ordered compatible pairs from \(P\) is \(\operatorname{tr}(PAPA)\). If \(d_{\rm out},d_{\rm in}\) are the row and column sums, then
\[
 \operatorname{tr}(PAPA)
 \ge p^2 S^2-2pq\|d_{\rm out}\|_2\|d_{\rm in}\|_2-q^2 S
 \ge p^2 S^2-O(S^{3/2}+q^2 S).
\]
The quadratic error follows from \(|\operatorname{tr}((PZ)^2)|\le\|PZ\|_F^2\le q^2S\). For the linear error the row bound \(D\) and column bound \(a\) satisfy \(Da\le2S\).

For (1) at full rank, choosing \(u\in N(y)\) gives at most \(q^2\) possibilities, and \(B(x,v)=1\), \(B(u,v)=\tau\), \(B(y,v)=(1-\tau)/\alpha\) then put \(v\) on an affine line avoiding zero. This gives \(O(q^2)\) exceptions per \(xy\), along with the \(O(q^2)\) exceptions of rank at most three. All compatible pairs must be exceptional in a \(K_{4,4}-e\)-free extension. Thus \(p^2 S^2\le O(S^{3/2}+q^2S)\), which implies \(S=O(q^4)\), since \(p=\Theta(q^{-1})\). Summing over \(O(\log q)\) classes proves the asserted bound. For a single level take both directions of every added edge in \(P\) at once, as all row and column sums are at most \(q^2\). The trace error is \(O(q^2 S)\), which gives \(S=O(q^4)\). \(\square\)

### Stability under a small number of deletions

The preceding obstruction still holds at the leading scale under deletions. If a \(K_{4,4}-e\)-free graph on \(U_0\) omits \(o(q^5)\) old edges, then it has only \(o(q^5)\) edges outside the old graph.

**Degree truncation.** For any bipartite \(K_{4,4}-e\)-free graph with side sizes \(1\le a\le b\), one has \(m=O(a^{2/3}b)\). To see this, first take a bipartite \(K_{3,3}-e\)-free graph with sizes \(s,t\). Every pair in the common neighborhood of a left-side pair of codegree at least three has codegree exactly two on the other side. Each recipient pair determines its sending pair. Thus the sum of \(\binom{c}{2}\) over these heavy left-side pairs is at most \(\binom{t}{2}\). Cauchy and the remaining codegrees, which are at most two, give \(\sum_{y\in Y}d(y)^2=O(s^2+st)\), and there are \(O(s\sqrt{t}+t\sqrt{s})\) edges.

Return to \(K_{4,4}-e\) and let \(T=\operatorname{tr}((L L^{\mathsf T})^2)\) for the \(a\)-by-\(b\) adjacency matrix \(L\). If \(u,v\) form an edge, the bipartite graph between their neighborhoods after removing \(u,v\) avoids \(K_{3,3}-e\). Summing its edge bound over root edges counts each four-cycle four times. Row degree squares sum to at most \(b\sqrt T\), column degree squares to at most \(a\sqrt T\), and \(m\le\sqrt{ab}T^{1/4}\). Thus
\[
 \sum_{uv\in E}d(u)\sqrt{d(v)}
 \le T^{1/4}\sqrt{b\sqrt T}\sqrt m
 \le a^{1/4}b^{3/4}T^{5/8}.
\]
The other orientation gives \(a^{3/4}b^{1/4}T^{5/8}\). Since \(T\) equals four times the four-cycle count plus both degree-square sums minus \(m\), we obtain \(T=O(b\sqrt T+a^{1/4}b^{3/4}T^{5/8})\), hence \(T^{1/4}=O(a^{1/6}\sqrt b)\) and \(m=O(a^{2/3}b)\).

In an arbitrary \(K_{4,4}-e\)-free graph of order \(\nu\), at most \(O(\nu h^{2/3})\) edges meet any \(h\)-vertex set. Apply the bipartite bound to its cut and use the balanced bound on its induced graph. Thus edges meeting vertices of degree above \(D\nu^{2/3}\) number \(O(D^{-2}\nu^{5/3})\).

**Counting surviving certificates.** Suppose the graph has \(\Omega(q^5)\) added edges. By taking \(D\) large and fixed, discarding those incident with high added-degree vertices and those inside scalar directions leaves an added adjacency matrix \(M_0\) with \(\Omega(q^5)\) edges and maximum degree \(O(q^2)\). Let \(J_0\) be the set of omitted old edges, with \(r=|J_0|=o(q^5)\). Count compatible pairs relative to the full old matrix \(A\). The trace bound gives \(\Omega(q^8)\) of them, since its error is \(O(q^7)\). At most \(O(q^7)\) of them are exceptions from the two preceding arguments. Each remaining pair has \(\Omega(q)\) distinct choices of the conic edge \(ab\) with two admissible other neighbors \(c,d\). This gives \(\Omega(q^9)\) certificates with both new edges in \(M_0\) and the other required edges old.

For vertices \(x,u\), set
\[
 g_x(u)=|N_{M_0}(u)\cap N_A(x)|,\qquad
 f_x(u)=|N_{M_0}(x)\cap N_A(u)| .
\]
The matrix of the \(g_x(u)\) is \(M_0A\) with rows indexed by \(u\). Its deviation from \(p\,d_{M_0}(u)\) has squared Frobenius norm at most \(q^2\|M_0\|_F^2=O(q^7)\). The old codegree between distinct vertices is at most \(q+1\), by the two-root conic description, or is zero for distinct proportional vertices. Also \(g_x(x)=0\). Consequently
\[
 W=\sum_{(x,b)\in\overrightarrow{J_0}}\ \sum_{u\in N_A(b)}g_x(u)^2
   =O(q^4r+q^8).
 \tag{3}
\]
Indeed the coefficient of \(g_x(u)^2\) on the left is \(|N_{J_0}(x)\cap N_A(u)|\). The sum of the coefficients is \(2q^2 r\). Each contributing coefficient with \(x\ne u\) is at most \(q+1\), while the square of the mean term \(p\,d_{M_0}(u)\) is \(O(q^2)\). For the reverse codegrees, the spectral bound gives \(\sum_{u\in N_A(b)} f_x(u)^2=O(q^4)\) uniformly in \(x,b\), by bounding the mean over \(q^2\) vertices and the deviation by \(q^2d_{M_0}(x)\).

An omitted cross edge \(xv\) or \(uy\) rules out \(O(q^4)\) certificates per edge. For \(xv\), there are \(O(q^3)\) old edges between the \(M_0\)-neighborhoods of \(x\) and \(v\), by the spectral bound and their sizes \(O(q^2)\). These edges are the other cross edges \(uy\), and each allows \(O(q)\) choices of \(ab\).

An omitted edge from one of \(x,u,y,v\) to one of \(a,b,c,d\) rules out at most \(O(\sum_{u\in N_A(b)} f_x(u)g_x(u))\) certificates if its role is \(xb\). In fact, choose \(u\in N_A(b)\), \(y\in N_{M_0}(x)\cap N_A(u)\), \(v\in N_{M_0}(u)\cap N_A(x)\), then \(a\) is a common old neighbor of \(b,y,v\). Such three distinct isotropic roots are independent if they have any common old neighbor: two proportional ones have none, and a hyperbolic plane spanned by two independent roots has no third isotropic direction. There are at most two choices of \(a\). The other vertices \(c,d\) are then determined by the other link neighbors. For the role \(xd\), the same count first determines \(a\) from \(d,y,v\), then determines \(b,c\) from the link. The interchanged roles have the same bound. By (3) and Cauchy all these omitted edges rule out \(O(\sqrt{r q^4 W})=o(q^9)\) certificates.

For a fixed omitted \(ab\), restrict the matrices \(M_0,A\) to rows \(N_A(b)\setminus\{a,b\}\) and columns \(N_A(a)\setminus\{a,b\}\), obtaining \(P,L\). The number of candidates for \(x,u,y,v\) is \(\operatorname{tr}((PL^{\mathsf T})^2)\le\|PL^{\mathsf T}\|_F^2\). Distinct columns of \(L\) have at most one common row, as two such rows would give an old \(K_{3,3}\) with \(a,b\). Column degrees of \(L\) are at most \(q+1\). Therefore this number is at most \((q+1)\sum P_{xy}+\sum_{x\in N_A(b)}g_a(x)^2\). The other two vertices are determined. For \(ad\) (or \(cb\)), restrict in the same manner to the neighborhoods of \(d,a\) (or \(b,c\)), and recover the other two vertices using the link. Summing the displayed bound over omitted edges gives \(O(q^2\sqrt{rW}+W)=o(q^9)\), since \(\sum P_{xy}\le q(\sum_{x\in N_A(b)}g_a(x)^2)^{1/2}\). Together the three categories rule out only \(o(q^9)\) certificates. Some copy therefore survives all omissions, a contradiction. \(\square\)

### Identifying vertices of the cone

Partition \(U_0\) into classes of size at most a fixed \(b_0\), and join two distinct classes whenever the old graph has any edge between them. If the resulting quotient avoids \(K_{4,4}-e\), then all but \(o(q^3)\) vertices of \(U_0\) are in singleton classes. In particular, contracting a positive proportion of vertices in bounded-size classes cannot improve the lower coefficient.

To prove this, complete the old bipartite block between every adjacent pair of classes, and add no edges within classes. There are only \(O(q^3)\) omitted old edges, and the expanded host has maximum degree \(O_{b_0}(q^2)\). Its additional edges number \(\Omega(q^5)\) if \(\Omega(q^3)\) vertices are in nonsingleton classes: for each such \(x\), choose another vertex \(z\) in its class. All but \(O_{b_0}(q)\) of the \(q^2\) old neighbors of \(z\) give new neighbors of \(x\), since \(|N_A(x)\cap N_A(z)|\le q+1\). Edges added within a scalar direction, if any, likewise number only \(O(q^4)\) in total and can be ignored.

The compatible-pair count then gives \(\Omega(q^9)\) certificates for \(K_{4,4}-e\), and only \(o(q^9)\) use omitted old edges. The certificate argument uses bounded maximum added degree and the old cone throughout and does not require that the expanded graph avoids \(K_{4,4}-e\). We show that only \(O_{b_0}(q^8)\) certificates repeat a class. Only pairs of vertices with no edge requirement can share a class once the omitted edges have been excluded. Among the four core vertices \(x,u,y,v\), repetition in one class forces \(u\) to be one of boundedly many choices for fixed \(x,y\), or forces \(v\) to be one of boundedly many choices. The remaining vertex has \(O(q^2)\) choices and the conic edge \(ab\) has \(O(q)\) choices. A repetition involving one core vertex and one vertex of the conic path \(c,b,a,d\) restricts that path vertex to a bounded set. In two conics of degree at most two it is on only a bounded number of those paths. Since the total number of compatible pairs is \(O(q^8)\) by the trace expansion, these repetitions rule out \(O_{b_0}(q^8)\) certificates.

For a repetition between \(a,c\), fix the two distinct vertices in their common class. Then \(y,v,b\) belong to \(N_A(a)\cap N_A(c)\), giving \(O(q^3)\) choices. The pairings with \(b,v\) put \(x\) in a two-root conic, and those with \(b,y\) put \(u\) in another, for \(O(q^2)\) choices together. The remaining \(d\) is determined. Sum over \(O_{b_0}(q^3)\) pairs in common classes, and argue symmetrically for \(b,d\).

Finally fix a possible collision \(c,d\) in one class. There are \(O(q^3)\) old paths \(c,b,a,d\), since \(a\in N_A(d)\) and for every \(a\ne c\) the choices of \(b\) are in \(N_A(a)\cap N_A(c)\). For fixed \(a,b,c,d\), the roots \(x,u\) lie in \(N_A(b)\cap N_A(d)\) and \(y,v\) in \(N_A(a)\cap N_A(c)\), two sets of size \(O(q)\). Exclude the four path vertices, and regard old edges between the sets as bipartite, with copies if the sets overlap. The cross graph contains no path of length three on four distinct original vertices. Otherwise \(a,b,c,d\) and the new four path vertices give \(K_{4,4}-M_2\) already in the old cone: all eight edges joining the two four-vertex groups in opposite parts are present by the two common-neighborhood conditions, and the potentially missing pair in each path is disjoint from that in the other. The only possible identification in a length-three path in the bipartite copies is between its endpoints. For a fixed middle edge, if there is a choice of an additional neighbor at both ends, every such choice must give coinciding endpoints. This forces a unique choice at each end. Hence each cross edge meets a vertex of degree at most two, and there are \(O(q)\) cross edges. The required old edges \(xv,uy\) give \(O(q^2)\) choices. This again leaves \(O(q^5)\) certificates per fixed same-class pair and \(O_{b_0}(q^8)\) in total.

The remaining certificate uses eight distinct classes, and therefore projects to the forbidden subgraph. \(\square\)

### Quantitative deletion and quotient bounds

With maximum added degree \(O(q^2)\), the deletion argument in fact gives \(m=O(q^4+q^{5/2}\sqrt r)\), where \(m\) counts all added edges and \(r\) counts omitted old edges. In the bounded-size quotient the number of vertices in nonsingleton classes is \(O_{b_0}(q^2)\).

Keep \(m\) in the certificate count and discard within-direction additions, of which there are only \(O(q^4)\). If \(m\) is sufficiently large compared with \(q^4\), the trace estimate gives \(\Omega(m^2/q^2)\) admissible compatible pairs, since both the spectral error and the exceptional pairs are \(O(q^2m)\). There are \(\Omega(m^2/q)\) certificates. In (3) the squared Frobenius error is \(O(q^2m)\), giving \(W=O(q^4r+q^3m)\). The three omission bounds are
\[
 O(q^4r),\qquad O(q^2\sqrt{rW}),\qquad O(q^2\sqrt{rW}+W).
\]
Their sum is \(O(q^4r+q^3m)\), using \(q^{7/2}\sqrt{rm}\le(q^4r+q^3m)/2\). If no certificate survives, then \(m^2=O(q^5r+q^4m)\), yielding the stated trade.

For the quotient suppose along a sequence that \(h/q^2\to\infty\), with \(h\) its number of vertices in nonsingleton classes. The completed-block construction gives \(m=\Omega(hq^2)\) even after discarding within-direction edges, and \(r=O(h)\). Thus \(m/q^4\to\infty\) and the omissions eliminate \(O(q^3m)=o(m^2/q)\) certificates. Repeating a class among the four core vertices accounts for \(O(mq^3)\), by fixing one new edge, the repeated class, the remaining core vertex, and then the path. Repeating a class between a core and a path vertex costs \(O(1)\) paths per compatible pair, hence \(O(m^2/q^2+q^2m)\) in total by the expanded trace bound. The repetitions among the path vertices contribute \(O_{b_0}(hq^5)\), by the per-collision estimates above and the \(O_{b_0}(h)\) pairs in common classes. Each of these bounds is \(o(m^2/q)\), so a certificate projects to the forbidden graph. \(\square\)

## Local maximality of the elliptic cone for the matching deletion

Let \(F=K_{4,4}-M_2\). On the full elliptic cone \(U_0\) over an odd field, delete \(r\) old edges \(R\) and insert a set \(M\) of previously absent edges. There are absolute constants \(\delta,C>0\) such that the following holds for large \(q\). If \(r\le\delta q^5\) and the resulting graph avoids \(F\), then
\[
 \bigl|\{xy\in M:d_R(x),d_R(y)\le\delta q^2\}\bigr|\le C r/q .
\]
In particular, when every vertex loses at most \(\delta q^2\) of its old neighbors, a nontrivial edit preserving \(F\)-avoidance strictly decreases the edge count. Taking \(r=0\) gives \(F\)-saturation of the old cone.

**Certificates with one new edge.** Count only new edges whose two endpoints satisfy the local bound, and denote their number by \(m\). For each oriented new edge \(xy\), choose an old edge \(ab\) with \(a\in N_A(y)\) and \(b\in N_A(x)\), where \(A\) is the old adjacency. There are \(q^2\) choices of \(b\), at most one of which is proportional to \(y\). All other choices have \(q+1\) old common neighbors with \(y\). The four roots \(a,b,x,y\) are distinct because \(xy\) is absent and \(A\) has no loops.

Normalize \(a,b\) to \((1,0,0),(0,1,0)\) by an isometry. The old cross graph on the other neighbors of \(b,a\) can be written as the incidence graph of nonzero points and lines avoiding zero in \(\mathbb F_{q^2}\). Explicitly, for a row \((1,\mathrm N(w),w)\) with \(w\ne0\) take the point \(w/\mathrm N(w)\), and for a column \((\mathrm N(z),1,z)\) with \(z\ne0\) take the line \(\mathrm{Tr}(u z^q)=\mathrm N(z)\). The two roots \(x,y\) thus give a nonincident point \(u_1\) and line \(\ell_1\). Choose distinct \(u_2,u_3\in\ell_1\) so the other sides of the resulting triangle avoid zero, and take the three columns from the sides of this triangle, indexed opposite their corners. To ensure distinct original vertices, exclude \(u_2,u_3\) of norm one. The line \(\ell_1\) meets the norm-one conic at most twice, and at most one point of \(\ell_1\) lies on the line from zero to \(u_1\). This leaves \(\Omega(q^2)\) choices. Row and column vertices across an off-diagonal pair cannot coincide by their pairing one, while coincidence on the other two diagonal pairs would force the corresponding point to have norm one.

Write the two additional rows as \(u,w\) and the two additional columns as \(v,z\), respectively. The new edge \(xy\) and the thirteen old edges
\[
 ab,\ ay,\ av,\ az,\ xb,\ ub,\ wb,\ xv,\ xz,\ uy,\ wy,\ uz,\ wv
\]
give \(F\). Thus the number of certificates is \(\Omega(mq^5)\).

**Charging deleted edges.** In the following matrix counts \(M\) denotes the symmetric adjacency of the \(m\) selected new edges, and \(R\) the adjacency of all deleted edges. The old graph satisfies \(A=p\mathbf1\mathbf1^{\mathsf T}+Z\), where \(p=\Theta(q^{-1})\) and \(\|Z\|\le q\). Write \(d_M,d_R\) for the two degree vectors and
\[
 \mathcal E=p^2mr+pq\|d_M\|_2\|d_R\|_2+q^2\sqrt{mr}.
\]
Expansion using \(A=p\mathbf1\mathbf1^{\mathsf T}+Z\), Cauchy and the Frobenius norms of \(M,R\) gives both \(\langle R,AMA\rangle=O(\mathcal E)\) and \(\langle RA,AM\rangle=O(\mathcal E)\).

- A deleted edge at \(x\) or \(y\) rules out \(O(q^3)\) certificates per incident pair of an added edge and a deleted edge. Fixing \(xb\) or \(ay\) fixes one root and leaves \(O(q)\) choices of the other and \(O(q^2)\) triangle choices. For \(xv\), the root \(a\) is in \(N_A(y)\cap N_A(v)\), and then \(b\) is in \(N_A(x)\cap N_A(a)\). This gives \(O(q^2)\) root choices. The fixed \(v\) prescribes a triangle side through \(u_1\), determining its intersection with \(\ell_1\) and leaving at most \(q\) choices of the other point. The remaining incident positions are symmetric. This category costs \(O(q^3\sum_t d_M(t)d_R(t))\).
- Deleting \(ab\) rules out \(O(q^2\langle R,AMA\rangle)\) certificates, by counting the four roots before the triangle.
- For deletion at \(av\), fix \(a,x\), choose \(v\) from \(N_R(a)\cap N_A(x)\) and \(y\) from \(N_A(a)\cap N_M(x)\). There are \(O(q)\) choices of \(b\) from \(N_A(a)\cap N_A(x)\). The fixed \(v\) leaves at most \(q\) triangle choices as above. Including the symmetric positions gives \(O(q^2\langle RA,AM\rangle)\).
- For deletion at \(uz\), the edges \(xz,uy\) are old, so the number of choices of \(x,y,u,z\) is \(O(\langle R,AMA\rangle)\). For a fixed choice the root pair \(a,b\) is an edge between \(N_A(y)\cap N_A(z)\) and \(N_A(x)\cap N_A(u)\). There are only \(O(q)\) such eligible edges. The second common neighborhood is a conic, and adjacency to \(a\) restricts it to a line except if \(a\in\langle x,u\rangle\). In that case \(a\) would be proportional to \(x\) or \(u\). The required edges \(ay,az,xz,uy,uz\) rule out the first possibility since \(xy\) is absent, and the second would give \(a=u\), which is excluded. Thus each eligible \(a\) has at most two partners. For fixed roots, \(u\) fixes its triangle point and leaves at most \(q\) choices of the remaining point. The same bound holds for \(wv\), giving \(O(q^2\langle R,AMA\rangle)\) for this category.

Every certificate must use a deleted old edge. The incident loss term is \(O(\delta m q^5)\), and the first term of \(q^2\mathcal E\) is \(O(mr)=O(\delta m q^5)\). Also \(\|d_R\|_2=O(q\sqrt r)\), since an old degree is \(q^2\), and \(\|d_M\|_2=O(q^{3/2}\sqrt m)\) by the order of the cone. Thus the remaining terms of \(q^2\mathcal E\) are \(O(q^{9/2}\sqrt{mr})\). After choosing \(\delta\) small enough, the certificate count gives \(mq^5=O(q^{9/2}\sqrt{mr})\), hence \(m=O(r/q)\). For the local maximality assertion, choose \(q\) large and decrease the local loss tolerance by a constant factor if necessary so that the global loss bound follows from the local one. \(\square\)

## A projective polarity construction that cannot improve the fifteen-edge lower coefficient

Let \(B\) be a set of directions in \(\operatorname{PG}(3,q)\), and fix a nondegenerate symmetric bilinear form \(\langle\cdot,\cdot\rangle\) on \(\mathbb F_q^4\). Take as vertices all nonzero vectors \(x\) with projective direction \([x]\in B\), with adjacency \(\langle x,y\rangle=1\) for distinct vertices. This is the affine representation of an ovoid-cone polarity construction with its apex and the polar hyperplane of its apex removed. In this construction, for any fixed \(\eta>0\), if \(|B|\ge(1+\eta)q^2\), then \(K_{4,4}-e\) occurs for all sufficiently large \(q\).

First suppose a projective line \(\ell\) contains at least five directions in \(B\). The planes \(u^\perp\) for directions \(u\in\ell\) cover the projective space, with their off-axis sets \(u^\perp\setminus\ell^\perp\) partitioning its complement of the line \(\ell^\perp\). Choose \(u\) so that \(|B\cap(u^\perp\setminus\ell^\perp)|\ge (|B|-q-1)/(q+1)\). An affine line \(L\) in the two-dimensional vector subspace of \(\ell\), with direction \(u\) and avoiding the zero vector, contains one vector of each projective direction in \(\ell\setminus\{u\}\). Thus it contains four vertices. Each direction of \(B\cap(u^\perp\setminus\ell^\perp)\) has a unique vector \(y\) with \(\langle x,y\rangle=1\) for every \(x\in L\). This supplies four vertices distinct from the four chosen on \(L\), giving \(K_{4,4}\).

Hence assume every projective line meets \(B\) in at most four points, in which case \(|B|=O(q^2)\) by counting the lines through any point of \(B\). Call the lines with at least three points of \(B\) rich, and write \(\mathcal L\) for their set. At each point of \(B\), at least \((|B|-1-(q^2+q+1))/2=\Omega_\eta(q^2)\) lines through that point are rich. This counts \(|B|-1\) other points, with at most one per nonrich line and at most three per rich line. As each rich line contains at most four points of \(B\), \(|\mathcal L|=\Omega_\eta(q^4)\).

There are \(\Omega_\eta(q^7)\) ordered pairs \((\ell,m)\in\mathcal L^2\) in which \(\ell\) meets the polar line \(m^\perp\) in one point. To see this, for any set \(\mathcal D\) of lines let \(d_{\mathcal D}(P)\) be its incidence count at \(P\). The point-line incidence matrix \(I\) has \(II^{\mathsf T}=(q^2+q)I_{\mathrm{id}}+J\), where \(I_{\mathrm{id}}\) is the identity matrix and \(J\) is all ones. Thus the squared deviation of \(d_{\mathcal D}\) from its mean is at most \((q^2+q)|\mathcal D|=O(q^6)\). The scalar product of the incidence counts for \(\mathcal L\) and \(\mathcal L^\perp\) is then their means' product times the number of points, with error \(O(q^6)\). The main term is \(\Omega_\eta(q^7)\), and equal lines overcount by only \(O(q^5)\).

Write \(u=\ell\cap m^\perp\) and \(v=m\cap\ell^\perp\). Each intersection is a single point, since the restricted bilinear pairing of the two two-dimensional spaces has rank one. There are \(O(q^6)\) ordered pairs with \(u\in B\): for each rich \(\ell\) there are at most four such \(u\), and then \(m\) lies in the plane \(u^\perp\), with \(O(q^2)\) choices. The same bound holds for \(v\in B\). Also there are only \(O(q^5)\) ordered pairs with \(|B\cap(u^\perp\setminus\ell^\perp)|<10\). In fact \(m\subset u^\perp\) and \(m\ne\ell^\perp\), so any rich such \(m\) has at least two \(B\)-points off \(\ell^\perp\). For any choice of \(u\) and \(\ell\) through it, there are \(O(1)\) lines determined by two such points. There are \(O(q^5)\) choices of \((u,\ell)\). Discard the analogous pairs for \(v\), too.

Take a remaining pair. Choose linear functions \(\lambda\) on the space of \(\ell\) and \(\mu\) on the space of \(m\) for which the restricted pairing is \(\lambda(x)\mu(y)\), since it has rank one. The affine lines \(\lambda(x)=1\) and \(\mu(y)=1\) avoid zero and have respective direction points \(u,v\). Each line therefore contains at least three vertices, and the two lines are complete to each other across chosen distinct vertices. If the lines meet, a common vector would be in \(\ell\cap m\); its restricted pairing with itself would be one. To avoid any possible overlap, one can discard all pairs \(\ell,m\) that intersect directly. Here is a bound for that discard under the polar-incidence condition: for fixed \(\ell\) and \(u\in\ell\), the line \(m\) lies in \(u^\perp\). If \(\ell\not\subset u^\perp\), \(m\) must pass through the unique intersection of \(\ell\) with that plane, giving \(O(q)\) choices of \(m\). If \(\ell\subset u^\perp\) but the restriction to \(\ell\) is not identically zero, there is at most one such \(u\), giving \(O(q^2)\) additional choices. Totally isotropic lines \(\ell\) number at most \(O(q^3)\): each lies in \(P^\perp\) for any of its points \(P\) and there are at most \(q+1\) lines through such \(P\) in that plane. Even allowing \(O(q^3)\) possible \(m\) per totally isotropic line, the total discard is \(O(q^6)\).

Finally \(|B\cap(u^\perp\setminus\ell^\perp)|\ge10\) lets one choose a fourth vertex adjacent to the three chosen on \(\ell\), and the symmetric plane condition allows the other fourth vertex adjacent to the three chosen on \(m\). Avoid previously chosen vertices in both choices, using the same unique scalar per direction as above. The only possibly missing cross edge is between these last two vertices. This gives \(K_{4,4}-e\). Thus enlarging only the set of directions in this cone construction cannot yield a fixed improvement over the coefficient \(1/2\). Indeed when \(|B|\le(1+o(1))q^2\), its order is \((q-1)|B|\), each degree is at most \(|B|\), and the edge coefficient is at most \(\tfrac12(1+o(1))\). \(\square\)

## A quantitative gap for complete bipartite patterns and their edge deletions

For fixed \(2\le r\le s\), there is a positive constant \(c_{r,s}\) such that for all sufficiently large \(n\),
\[
 \operatorname{ex}(n;K_{r,s})-\operatorname{ex}(n;K_{r,s}-e)\ge c_{r,s}n^{2/r}.
\]
Take an extremal \(K_{r,s}-e\)-free graph \(G\), with \(m=O_{r,s}(n^{2-1/r})\) by the complete-bipartite upper bound. Choose uniformly a \(p\)-edge matching in the complete graph on its vertices, for \(p=\lfloor\delta n^{2/r}\rfloor\) and a small fixed \(\delta>0\). The expected number of chosen edges already in \(G\) is \(O(pm/n^2)=o(p)\). Two distinct matching edges conflict if, on the same four endpoints, there is a two-edge matching of \(G\) different from the chosen pair. Each pair of disjoint edges of \(G\) gives at most two candidate conflicts, and any fixed pair of disjoint edges has probability \(O(p^2/n^4)\) of being chosen. Hence the expected number of conflicts is at most \(O(p^2m^2/n^4)\le O_{r,s}(\delta p)\). Choose \(\delta\) so that some matching has fewer than \(p/2\) chosen old edges and conflicts combined. Remove the old edges and one edge from every surviving conflict. Add the remaining at least \(p/2\) edges to \(G\).

Any \(K_{r,s}\) in the augmented graph uses at least two added edges, since otherwise \(G\) already contained \(K_{r,s}-e\). They would be disjoint, and the two alternative edges across the same \(2+2\) vertices of the copy belong to \(G\), because added edges form a matching. This contradicts the absence of conflicts. The inequality follows. In the top comparison of #766, use \(r=\lfloor k/2\rfloor\), \(s=\lceil k/2\rceil\). In the last eight-vertex comparison it gives a gap of order at least \(n^{2/3}\) to the \(K_{3,5}\) candidate.

## Theorem Y. The thirteen-to-fourteen step on ten vertices

Every fourteen-edge bipartite graph on ten vertices contains at least one of \(K_{2,3}\), \(Q_3-v\), and the domino \(D\). In particular,
\[
 f(n;10,13)=(1/2+o(1))n^{3/2},\qquad
 f(n;10,14)\ge(0.5180\ldots-o(1))n^{3/2}.
\]
The first formula is Theorem U. For the second use Füredi's \(K_{2,3}\) bound, the twofold polarity blow-up for \(Q_3-v\) (Theorem D), and the domino lower bound in Theorem R.

**Classification.** Suppose the pattern is \(K_{2,3}\)-free. A split \(2+8\) or \(3+7\) is impossible by counting neighbor pairs on the smaller side. In particular \(3+7\) gives at least seven pairs at fourteen edges, more than the capacity of six. For a split \(4+6\), a degree-four column forces all other columns to have degree at most two. At fourteen edges they then use five distinct pairs. Two such pairs intersect in a single row and give a domino with the degree-four column. If there are three degree-three columns, they miss distinct rows, and the three columns give \(Q_3-v\). Otherwise to reach fourteen edges there must be two degree-three columns with two common rows and four degree-two columns. Write the triples as \(abc\) and \(abd\). A degree-two column \(ab\) gives \(K_{2,3}\), and any of \(ac,bc,ad,bd\) gives a four-cycle sharing exactly an edge with the four-cycle on \(a,b\) and the two triples. Thus without a domino all four degree-two columns would use \(cd\), again giving \(K_{2,3}\).

In a split \(5+5\), a full column leaves at most thirteen edges in total by the bound of two on every other column. At a degree-four column \(C\), every other column shares at most two neighbors with \(C\). If \(D\) is absent, the shared pairs for columns meeting \(C\) twice must be pairwise disjoint, as equal pairs give \(K_{2,3}\) and pairs meeting at one row give a domino. Hence at most two such columns are possible. A second degree-four column is impossible because two four-sets on five rows intersect in at least three rows. To reach fourteen edges, there must now be two degree-three columns and two degree-two columns. The degree-three columns have disjoint pairs in \(C\) and both meet the outside row. Each degree-two column must meet the outside row and a row of \(C\). Such a degree-two column and the degree-three column containing that same pair yield a four-cycle sharing exactly an edge with the cycle between the degree-three column and \(C\), giving \(D\). This rules out degree four on either side by symmetry. With all degrees at most three, each side has degrees \(3,3,3,3,2\). Counting row pairs across columns gives at least thirteen incidences across ten possible pairs. So there are at least three four-cycles, because each pair has codegree at most two. In a \(K_{2,3}\)-free graph any two distinct four-cycles sharing an edge must share exactly that edge, so in a domino-free graph the cycles are edge-disjoint. At maximum degree three they must then be vertex-disjoint, impossible for three cycles on ten vertices. This finishes the classification. \(\square\)

### The eleven-to-twelve step on nine vertices

For all sufficiently large \(n\),
\[
 f(n;9,12)=\operatorname{ex}(n;W_2(K_3)).
\]
Indeed the only twelve-edge bipartite pattern on nine vertices avoiding \(K_{2,3}\), \(Q_3-v\) and the domino is \(W_2(K_3)\). For the \(3+6\) split, each column must have degree two, with each of the three pairs used exactly twice. This follows because twelve edges require at least six pair incidences, and equality in the capacity of six requires uniform degree two. A \(2+7\) split contains \(K_{2,3}\). In the \(4+5\) split a degree-four column forces all four other columns to have degree two, with distinct row pairs. Two intersecting pairs give a domino with the full column. If there are at least three degree-three columns then three of them give \(Q_3-v\). Otherwise the only possible degrees are \(3,3,2,2,2\). The two degree-three columns share a row pair and, exactly as in the \(4+6\) argument of Theorem Y, a degree-two column outside their two missed positions gives a domino or \(K_{2,3}\). The single pair of missed positions can be used at most twice. Thus all alternatives have a lower coefficient above \(1/2\), while Theorem V supplies \(1/2\) for \(W_2(K_3)\).

Moreover \(W_2(K_3)\) contains a four-cycle after deletion of any one vertex. Joining an added universal vertex to an extremal \(C_4\)-free graph on \(n-1\) vertices therefore avoids \(W_2(K_3)\) and yields
\[
 f(n;9,12)\ge \operatorname{ex}(n-1;C_4)+n-1
 \ge \operatorname{ex}(n;C_4)+n-O(\sqrt n).
\]
For the second inequality delete a vertex of minimum degree in an extremal \(C_4\)-free graph on \(n\) vertices and use the \(C_4\) upper bound.

The exact comparison follows because \(W=W_2(K_3)\) is edge-transitive. Permutations of the three branch vertices take any core edge to any other and can swap its two endpoints. The two internal vertices for each core edge can also be swapped independently. These automorphisms act transitively on the twelve subdivision edges. Fix any edge \(e\in E(W)\) and take an extremal \((W-e)\)-free graph on \(n\) vertices. Adding any missing edge cannot create \(W\): deleting the newly added edge from such a copy would give a copy of \(W-e\) already present. The \((W-e)\)-free graph has a missing edge for large \(n\). Therefore
\[
 f(n;9,11)\le \operatorname{ex}(n;W-e)<\operatorname{ex}(n;W)=f(n;9,12)
\]
for all sufficiently large \(n\). This proves strictness even though both leading coefficients are \(1/2\). \(\square\)

## Theorem Z. A smaller upper coefficient at thirteen edges on nine vertices

Take three branch vertices \(a,b,c\) and one vertex joined to all three. For each of the pairs \(ab,ac\) add two new common neighbors, and for \(bc\) add one new common neighbor, all distinct. Call the resulting nine-vertex thirteen-edge graph \(J^*\). Then
\[
 f(n;9,13)\le\operatorname{ex}(n;J^*)\le
 \left(\sqrt{\frac57}+o(1)\right)n^{3/2}.
\]
The coefficient is \(0.84515\ldots\), below the earlier \(\sqrt3/2\) bound. The first argument below obtains \(\sqrt{29/10}/2\). The final refinement gives the stated bound.

### Incidences between pairs of codegree at least six

In a \(J^*\)-free graph \(G\), let \(P\) denote the graph of pairs whose codegree is at least six. Fix a receiver pair \(u,v\) of vertices of \(G\), and put \(S=N(u)\cap N(v)\). Consider a path \(b-a-c\) of two edges of \(P[S]\). Use \(u\) as the common neighbor of the three branches \(a,b,c\), and \(v\) as the single additional common neighbor for \(b,c\). For each of \(ab,ac\), every pair codegree is at least six. After excluding \(u,v\) and the third branch vertex, each pair has at least three available witnesses. One can select two per pair with all four distinct unless both available sets are identical sets of size three. In this exception \(a,b,c\) themselves form a triangle in \(G\), both sending pairs have codegree exactly six, and the available three, together with \(u,v\), are five common neighbors of the triangle. Each such triangle is determined by an edge of codegree six and one of its common neighbors, and there are \(O(e(G))\) of them. Each supports at most a bounded number of these incidences, since all its common neighbors belong to the common neighborhood of a pair of codegree six.

So by deleting a total of \(O(e(G))\) incidences over all receivers, the induced graphs \(P[S]\) become matchings. This can be done by deleting both edges of every exceptional two-edge path. Double counting opposite pairs gives
\[
 \sum_{c(x,y)\ge6}\binom{c(x,y)}2
 \le \sum_{x<y}\lfloor c(x,y)/2\rfloor+O(e(G)).
\]
Since \(\binom j2\ge(5/2)j\) for \(j\ge6\), this bounds the global square-sum of codegrees by \(O(n^2)\). In particular the sum of squared degrees is \(O(n^2)\).

### Discarding large witnesses in one neighborhood

Fix \(K\ge7\). For an opposite pair \(x,y\) and a witness \(v\in N(x)\cap N(y)\), remove from its additional witnesses those \(w\) with \(c(v,w)>K\). At most one is removed for each \(v\), because the argument above cannot have an exceptional path of pairs of codegree at least six if either pair has codegree greater than \(K\). Also, for a fixed receiver \(x,y\), an edge of codegree greater than \(K\) in its common neighborhood has no adjacent edges of \(P\) there. Let \(A_j\) count the pairs of codegree \(j\), for \(j=2,3\), whose common neighborhood contains an edge of codegree greater than \(K\). They each lose two ordered witness contributions. The matching count restricted to sending pairs of codegree between six and \(K\) now gives
\[
 \sum_{6\le c(x,y)\le K}\binom{c(x,y)}2+A_2+A_3
 \le \sum_{x<y}\lfloor c(x,y)/2\rfloor+O(e(G)).
\tag{Z.1}
\]

In \(N(v)\) put edges of weight two at pairs with at least two remaining additional witnesses, weight one at pairs with exactly one, and zero elsewhere. A triangle with two edges of weight two and another positive edge would give \(J^*\) with common neighbor \(v\), unless a branch vertex is a witness or two distinct pairs share an allowed witness. The first event across all neighborhoods is counted by \(O(\sum_{vw\in E(G)}c(v,w)^2)=O(n^2)\): count the two other branches adjacent to a branch witness \(w\in N(v)\). The second event is bounded by \(\sum_{v,w:\,v\ne w,\ c(v,w)\le K}\binom{c(v,w)}3=O_K(n^2)\), using the square-sum bound.

Consequently deleting \(o(n^2)\) local edges summed over \(v\) makes every local weighted graph free of such triangles, for each fixed \(K\). To justify this, neighborhoods of size at most \(\eta\sqrt n\) have \(O(\eta^2 n^2)\) edges altogether. In larger neighborhoods \(O_K(n^2)\) bad triangles in total is \(o(n^{5/2})\), so only \(o(n)\) vertices with \(d(v)\ge\eta\sqrt n\) can have bad triangle density exceeding any fixed positive tolerance. One may first trim the graph to \(\Delta=O(\sqrt n)\), losing at most an arbitrarily small fixed multiple of \(n^{3/2}\) by the degree square-sum bound. Then the exceptional vertices have only \(o(n^2)\) local edges altogether. In the remaining neighborhoods use triangle removal on three copies of \(N(v)\), where the first copy is joined to the other two by weight-two edges and the latter two copies are linked by all positive edges. Projecting the deletions back gives the assertion after letting the tolerances and \(\eta\) tend to zero. All degree, incidence, and codegree counts here refer to the trimmed graph when trimming is used.

A weighted graph on \(d\) vertices with no triangle of that type has total weight at most \(d^2/2\). If it has no weight-two edge this is immediate. Otherwise remove the endpoints of a weight-two edge. Each other vertex contributes at most two to the removed weight, and the edge itself contributes two. The bound follows by induction, since \(d^2/2-(d-2)^2/2=2d-2\). Summing this over the neighborhoods and using \(\sum_v d(v)^2/2=\sum_{x<y}c(x,y)+e(G)\) gives
\[
 \sum_{c(x,y)\ge3}c(x,y)-N_1-2A_2-2A_3\le o(n^2),
\tag{Z.2}
\]
where \(N_1\) is the number of pairs of codegree one. Indeed a codegree-one pair has zero local weight at its sole witness, a codegree-two pair has total weight two except for the two losses counted by \(A_2\), a codegree-three pair has total weight six except for the two losses counted by \(A_3\), and a codegree of at least four contributes weight two at every witness.

### Combining the two counts

For nonnegative integers \(j\) set \(r(0)=0\), \(r(1)=-1\), \(r(2)=0\), and \(r(j)=j\) for \(j\ge3\). Put \(s(j)=\mathbf 1_{j\ge6}\binom j2-\lfloor j/2\rfloor\). The elementary inequality
\[
 j\le\frac{29}{10}+\frac9{20}r(j)+\frac{13}{200}s(j)
    -\frac{167}{200}\mathbf 1_{j\in\{2,3\}}
\]
holds for all \(j\). For \(j\le5\) check the six values directly. For \(j\ge6\), it suffices to verify \((11/20)j-(13/200)(\binom j2-\lfloor j/2\rfloor)\le29/10\); the maxima of the even and odd quadratics on the integers occur at ten and nine, respectively.

Sum the inequality over pairs with codegree at most \(K\). Use (Z.1) with coefficient \(13/200\) and (Z.2) with coefficient \(9/20\), with \(\sum_{c>K}c=O(n^2/K)\) by the square-sum bound. The total coefficient of \(A_2+A_3\) on the upper side is \(2(9/20)-13/200=167/200\), and it is absorbed by the displayed indicator term. Thus \(\sum_{x<y}c(x,y)\le(29/10)\binom n2+o(n^2)+O(n^2/K)\). In deriving this bound \(K\) is fixed during the limit in \(n\). Let \(K\) tend to infinity and let any trimming loss tend to zero. Cauchy applied to the degree sum proves the result. \(\square\)

### Refinement using codegree-five senders

In the opposite-pair argument take \(P\) to include all pairs of codegree at least five. Call a codegree-five pair closed if its five common neighbors have at least three common neighbors. Reconsider a path \(b-a-c\) of two sending edges in a receiving common neighborhood \(S=N(u)\cap N(v)\), with the same assignment of \(u,v\) in \(J^*\). The witness pools for \(ab,ac\) each have size at least two after exclusions. If the embedding fails their union has size at most three, so the pools intersect and the three branches have at least three common neighbors, including \(u,v\). Also both sending codegrees are at most six.

If some excluded branch vertex was itself a possible witness, one of the two sending pairs is an edge of \(G\). For example, if \(c\) was available for \(ab\), then \(ac\) is an edge of \(G\). The third branch is adjacent to three vertices in the common neighborhood of that sending pair, a set of size at most six. Every triple has codegree at most five since \(K_{3,6}\) contains \(J^*\). Thus there are a bounded number of completions per such edge of \(G\), including the choice of receiver among pairs of the at most six common neighbors. There are \(O(e(G))\) exceptional paths of this kind. Remove their sending incidences as before. In any other surviving path the two pools each have size at least three, and failure forces them to be identical sets of size three. The two sending pairs then both have codegree five and identical common neighborhoods, and they are both closed.

It follows that on each receiver's common neighborhood the surviving sending graph consists of isolated sending edges and components of closed sending edges with the same common neighborhood. Such a component has at most five vertices, since each is adjacent to the five vertices of the shared common neighborhood and \(K_{6,5}\) contains \(J^*\). An isolated sending edge of a nonclosed pair occupies one matching slot. Each component on \(j\le5\) vertices occupies at least one matching slot per five of its edges, in the sense that \(\binom j2/5\le\lfloor j/2\rfloor\). Over disjoint components these slots sum to at most the floor of half the common-neighborhood size. Therefore (Z.1) holds with the summand replaced by \(\binom{c(x,y)}2\) for nonclosed codegree-five pairs and codegrees from six to \(K\), and by \(2\) for closed codegree-five pairs. The contributions \(A_2,A_3\) still each occupy a separate matching slot. Equation (Z.2) is unchanged.

For each pair, let \(s(j)\) now denote the revised incidence charge minus \(\lfloor j/2\rfloor\); for \(j<5\) the charge is zero. With \(r(j)\) as above, the inequality
\[
 j\le \frac{20}{7}+\frac37 r(j)+\frac1{14}s(j)
     -\frac{11}{14}\mathbf 1_{j\in\{2,3\}}
\]
holds in both type-five cases. For \(j\le5\) this is direct, and for \(j\ge6\) it follows from \(8j-\binom j2+\lfloor j/2\rfloor\le40\), checked separately on even and odd \(j\). The coefficient of \(A_2+A_3\) is now \(2(3/7)-1/14=11/14\), so the same summation gives the upper bound \(20/7\) in place of \(29/10\) for the mean codegree. This proves the improved edge coefficient. \(\square\)

### The remaining fourteen-edge exceptional pattern on nine vertices

Every fourteen-edge bipartite pattern on nine vertices contains \(K_{2,4}\), \(K_{3,3}\) or \(J_{\mathrm{dis}}\), or is the cube with one added vertex adjacent to two vertices on one side. The split \(2+7\) is immediate. In the \(3+6\) split, avoiding \(K_{2,4}\) requires each pair of rows to miss at least three positions between them, which is impossible with four missing positions total. In a \(4+5\) split, a full row would force the other three rows to have degree three, since each misses at least two positions and there are six holes. Two of their triples overlap in at least two vertices, since three three-sets on five points cannot meet pairwise in at most one. They give \(K_{3,3}\) if equal and \(J_{\mathrm{dis}}\) otherwise, using the full row. With a full column and no other full column, the four others have a total of ten entries and thus at least two degree-three columns. These, with the full column, give the same alternatives with the sides exchanged. Two full columns themselves give \(K_{2,4}\).

The columns therefore have degrees \(3,3,3,3,2\). If the four triples miss distinct rows, there is a cube and one added degree-two column. Otherwise a triple \(T\) occurs at least twice, and three such copies give \(K_{3,3}\). If it occurs exactly twice, the other triples \(U,V\) must miss distinct rows of \(T\), since otherwise they make a \(K_{2,4}\) on a pair from \(T\). The two copies of \(T\) and the columns \(U,V\), restricted to the three rows in \(T\), give \(J_{\mathrm{dis}}\). This proves the claim. The first three alternatives have lower coefficients at least \(\sqrt3/2\) at the \(n^{3/2}\) scale. The cube extension is the remaining obstruction to using Theorem Z for \(f(n;9,13)<f(n;9,14)\).

## A quantitative upper error for subdivisions with a bipartite core

Under the hypotheses of Theorem V for \(W_t(B)\), now suppose \(B\) is bipartite with parts of sizes \(r,s\) and \(t\ge2\). Then
\[
 \operatorname{ex}(n;W_t(B))\le
 \frac{\sqrt{t-1}}{2}n^{3/2}+O_{B,t}\bigl(n^{3/2-1/(4rs+2)}\bigr).
\]
Use the same square-sum bound and trim at maximum degree \(n^{1/2+\eta}\), with \(\eta=1/(4rs+2)\). The number of deleted edges is \(O(n^{3/2-\eta})\). In the pair graph \(R\) of codegree at least \(t\), the bad-branch count is now \(O(n^{v(B)-1/2+\eta})\), since the triple-collision count is at most \(\sum_v d(v)^3=O(n^{5/2+\eta})\). The two-branch case follows directly from \(K_{2,t}\).

If \(R\) has edge density \(p=2e(R)/n^2\), iterated Jensen bounds below the number of homomorphisms of \(K_{r,s}\) by \(p^{rs}n^{r+s}\). At most \(O(n^{r+s-1})\) of them identify vertices, and every injective one includes a copy of \(B\) that can be completed in at most \(n^{r+s-v(B)}\) ways. Hence \(p^{rs}=O(n^{-1/2+\eta})\). By Cauchy the codegree excess over \(t-1\) has total \(O(n^2\sqrt p)\), and the degree moment bounds
\[
 2e(G)\le \sqrt{t-1}\,n^{3/2}
 +O\!\left(n^{3/2-\eta}+n^{3/2-(1/2-\eta)/(2rs)}\right).
\]
The two error exponents agree by the choice of \(\eta\). \(\square\)

## Large common neighborhoods force dense linear triple systems

Let \(F=K_{4,4}-M_2\), \(q=n^{1/3}\), and fix \(\epsilon>0\). Suppose \(G\) is an \(n\)-vertex \(F\)-free graph with at least \((1/2+\epsilon)n^{5/3}\) edges. For all sufficiently large \(n\), there is a spanning subgraph of \(G\) with at least \((1/2+\epsilon/2)n^{5/3}\) edges and a linear three-uniform hypergraph \(\mathcal H\) on that subgraph's vertex set with the following properties. Linearity means that a vertex pair belongs to at most one hyperedge. All neighborhoods and codegrees below are in the subgraph.

- There are \(\Omega_\epsilon(n^2)\) hyperedges \(A\), each with common neighborhood \(S_A\) of size \(\Theta_\epsilon(q)\).
- For \(\Omega_\epsilon(n^2)\) pairs \(P=\{x,y\}\), the common neighborhood \(S_P\) has size \(\Theta_\epsilon(q)\) and \(\mathcal H[S_P]\) has \(\Omega_\epsilon(q^2)\) hyperedges.
- If \(A\in\mathcal H[S_P]\), every vertex \(z\in S_A\setminus P\) has \(N(z)\cap S_P=A\). In particular, the additional common-neighbor sets \(S_A\setminus P\) of those hyperedges are pairwise disjoint.
- There are \(\Omega_\epsilon(n^3)\) configurations of three hyperedges \(A_{ab},A_{ac},A_{bc}\) on six vertices, with two of the hyperedges meeting in each of the distinct vertices \(a,b,c\) as indicated by their subscripts. All three hyperedges have exactly two common witnesses in the graph, meaning \(|S_{A_{ab}}\cap S_{A_{ac}}\cap S_{A_{bc}}|=2\).

**Proof.** By Theorem M, \(\sum_v d(v)^2=O(n^{7/3})\) and \(C_4(G)=O(n^{8/3})\). Discard edges at vertices with degree greater than \(Cq^2\), losing \(O(n^{5/3}/C)\) edges. Then prune vertices successively while their positive degrees are below \(\delta q^2\), losing at most \(\delta n^{5/3}\) further edges. Choose \(C\) large and \(\delta\) small in terms of \(\epsilon\). Keep discarded vertices as isolates. The density bound after trimming is as claimed, with all nonzero degrees between \(\delta q^2\) and \(Cq^2\).

If \(A\) is any triple with \(|S_A|\ge5\), every \(w\notin A\) has at most two neighbors in \(S_A\). Three neighbors and a fourth vertex of \(S_A\) distinct from \(w\) give \(K_{4,4}-e\), which contains \(F\). Consequently \(|S_A|\delta q^2\le 3|S_A|+2n\), so \(|S_A|=O_\epsilon(q)\). Further, if \(A\ne B\) and both common neighborhoods have size at least five, then \(|S_A\cap S_B|\le2\). Indeed, a vertex in \(B\setminus A\) cannot have three neighbors in \(S_A\). Theorem Q's extension count with this maximum triple codegree shows that the total number of \(K_{3,3}\) copies is \(O_\epsilon(q n^{8/3})=O_\epsilon(n^3)\). Its initial pointwise inequality also gives
\[
 2\sum_{P}\binom{c(P)}3\le\sum_v\binom{d(v)}3+\sum_v t_v=O_\epsilon(n^3).
\]
Here the degree bound handles the first term and the \(K_{3,3}\) count handles the second. Hence \(\sum_P c(P)^3=O_\epsilon(n^3)\).

Theorem Q gives \(\sum_{A:c(A)\ge\gamma q}\binom{c(A)}3=\Omega_\epsilon(n^3)\) for some \(\gamma>0\). Each summand is \(O_\epsilon(n)\), so there are \(\Omega_\epsilon(n^2)\) such triples. For a fixed pair \(R\), consider the triples of this type containing \(R\). The sets \(S_A\) for these triples lie in \(S_R\) and pairwise intersect in at most one vertex. If two shared two vertices, choose those vertices and one additional private vertex from each of \(S_A,S_B\), avoiding the four vertices of \(A\cup B\). This is possible by the bound of two on the intersection and the lower bound \(\gamma q\) on the sizes. With \(A\cup B\) as the rows and the four chosen vertices as the columns, these edges form \(F\). Therefore the number of eligible triples containing \(R\) is at most \(\binom{c(R)}2/\binom{\lceil\gamma q\rceil}2\). The number touching any pair of codegree greater than \(Kq\) is at most
\[
 O_\epsilon(q^{-2})\sum_{R:\,c(R)>Kq} c(R)^2=O_\epsilon(n^2/K).
\]
Choose \(K\) sufficiently large and discard those triples. There are still \(\Omega_\epsilon(n^2)\) candidates and each pair lies in at most a constant number of them. A greedy selection that keeps one triple and discards all others sharing a pair with it gives the linear \(\mathcal H\).

Now \(\sum_P e(\mathcal H[S_P])=\sum_{A\in\mathcal H}\binom{c(A)}2=\Omega_\epsilon(n^{8/3})\). Linearity gives \(e(\mathcal H[S_P])\le \binom{c(P)}2/3\). The pairs of codegree greater than \(Lq\) contribute only \(O_\epsilon(n^{8/3}/L)\), again by the cube moment on pair codegrees. Choose \(L\) large enough. Each other pair contributes at most \(O_\epsilon(q^2)\), so \(\Omega_\epsilon(n^2)\) of them must contribute \(\Omega_\epsilon(q^2)\), and these have \(c(P)=\Theta_\epsilon(q)\).

If \(A\subseteq S_P\), then \(P\subseteq S_A\). For \(z\in S_A\setminus P\), every \(w\in N(z)\cap S_P\) is adjacent to all three vertices of \(P\cup\{z\}\) in \(S_A\). By the at-most-two-neighbor property such \(w\) must belong to \(A\). The reverse inclusion follows from \(z\in S_A\). This proves the disjointness assertion.

Finally, for each of the \(\Omega_\epsilon(n^2)\) pairs \(P\) with a dense \(\mathcal H[S_P]\), form the graph of pairs covered by its hyperedges, on \(S_P\). It has \(\Omega_\epsilon(q^2)\) edge-disjoint triangles, one per hyperedge. The triangle removal lemma gives \(\Omega_\epsilon(q^3)\) triangles. Only \(O_\epsilon(q^2)\) are hyperedges, and any other triangle uses pairs from three distinct hyperedges. By linearity the three hyperedges have the asserted six distinct vertices. The three neighborhoods share \(P\) and, by their pairwise intersection bound, no third witness. Thus any configuration is counted at only one \(P\). Summing gives the asserted number. \(\square\)

These configurations alone do not force \(F\): the graph formed from two vertices complete to the six vertices, with one additional neighbor of each of the three selected triples, avoids \(F\). More generally, with two full columns and all other columns supported on triples of a linear hypergraph, a copy of \(F\) would need two of those triples to meet in at least two rows. An argument ruling out the dense case needs to use the compatibility of the triple systems for different pairs \(P\).

## Arbitrary vertex restrictions in the four-dimensional bilinear construction

Let \(B\) be any nondegenerate symmetric bilinear form on \(\mathbb F_q^4\). For \(U\subseteq\mathbb F_q^4\setminus\{0\}\), take the graph with vertex set \(U\) and edges \(xy\) for distinct \(x,y\) with \(B(x,y)=1\). If this graph avoids \(K_{4,4}-e\), then \(|U|\le(1+o(1))q^3\) as \(q\to\infty\). In particular subsets of size \(\Theta(q^3)\) in this construction cannot improve the leading lower coefficient \(1/2\) for \(K_{4,4}-e\). The set \(U\) may be chosen arbitrarily, including with incomplete scalar fibers.

In this construction \(K_{4,4}-e\)-freeness and \(K_{4,4}-M_2\)-freeness are equivalent. To see the reverse implication from the larger pattern to the smaller avoidance condition, fix rows \(a,b\) and columns \(p,r\) that span a four-cycle in the relation \(B=1\). Their opposite-pair common fibers are the affine planes
\[
 P=\operatorname{aff}\{a,b\}^{*},\qquad R=\operatorname{aff}\{p,r\}^{*}.
\]
The two pairs consist of linearly independent vectors, as a pair of distinct proportional vectors cannot both pair to one with a third vector. Put \(e=b-a\) and \(g=r-p\). Choose \(f\) so that \(e,f\) is a basis of the directions of \(R\), and \(h\) so that \(g,h\) is a basis of the directions of \(P\). For \(X=a+t e+s f\in R\) and \(Y=p+u g+v h\in P\), the defining orthogonality equations give
\[
 B(X,Y)=1+sv B(f,h).
\]
The coefficient \(B(f,h)\) is nonzero. If it vanished, the two direction spaces would be entirely orthogonal, which by nondegeneracy would give \(\langle p,r\rangle^{\perp_B}=\langle a,b\rangle\), contrary to \(B(a,p)=1\). It follows that across the two common fibers every edge has one endpoint in the original affine row line or the original affine column line, and every cross pair with such an endpoint is related. Here \(\perp_B\) denotes ordinary linear orthogonality for \(B\).

For an occurrence of \(K_{4,4}-M_2\) choose its four full vertices as \(a,b,p,r\). The two other rows and the two other columns have a matching of size two across their \(2\times 2\) block. In the relation just described, a block with a matching of size two has at least three of its four edges. Thus the eight vertices already contain \(K_{4,4}-e\), proving the equivalence. The preceding tangent-plane construction avoids both patterns.

**Proof.** If the size assertion fails for some fixed \(\eta>0\), pass to an induced subgraph with \(n=|U|=\lceil(1+\eta)q^3\rceil\). In the ambient graph on nonzero vectors, including loops when \(B(x,x)=1\), the adjacency matrix \(A\) has degree \(q^3\). For two independent vectors the common-neighbor count is \(q^2\), and for distinct proportional vectors it is zero. Consequently \(A^2=q^2(J-R)+q^3 I\), with \(R\) the block matrix of the partition into one-dimensional directions, equal to one within each block. On vectors perpendicular to the all-ones vector, \(A\) has operator norm at most \(q^{3/2}\) since \(R\) is positive semidefinite. Restricting to \(U\) and removing loops yields
\[
 e(G)=\frac{q^3}{2(q^4-1)}n^2+O(q^{3/2}n)
      =\left(\frac{(1+\eta)^{1/3}}{2}+o(1)\right)n^{5/3}.
\]
The graph-independent supersaturation bound (Q.1) therefore gives \(\Omega_\eta(n^3)=\Omega_\eta(q^9)\) copies of \(K_{3,3}\). We show that avoidance of \(K_{4,4}-e\) bounds that count by \(O_\eta(q^8)\).

### Dual affine lines and planes

For an affine subspace \(X\) write \(X^*=\{y:B(x,y)=1\text{ for all }x\in X\}\). If \(X\) avoids zero, \(X^*\) is an affine subspace of dimension \(3-\dim X\), also avoiding zero. This follows by imposing orthogonality to the direction space of \(X\) and one independent equation with right side one. Symmetry and the dimension formula give \((X^*)^*=X\). If \(X\) contains zero then \(X^*\) is empty. In particular there is a bijection between affine lines avoiding zero and affine planes avoiding zero.

Every \(K_{3,3}\) has one collinear side. If one side is affinely independent then its affine plane has a common-neighbor set in an affine line, so the other side is collinear. The line on a collinear side cannot contain zero. For such a line \(L\), put \(b_L=|U\cap L|\) and \(s_L=|U\cap L^*|\). It suffices to bound
\[
 \sum_{L:\,b_L\ge3}\binom{b_L}3\binom{s_L}3.
\]
There are only \(O_\eta(q^5)\) lines with \(s_L\le(1+\eta/2)q\). Indeed a uniformly random affine plane has mean intersection size \(n/q^2\) with \(U\), and variance at most \(n/q^2=O_\eta(q)\). For the variance, the inclusion indicators of distinct points have nonpositive covariance, since given one point there is probability \((q^2-1)/(q^4-1)\le q^{-2}\) of including a second. Chebyshev and the \(O(q^6)\) total affine planes bound the number of planes below the threshold. Restricting to planes avoiding zero and using duality gives the line count.

For each such line with \(s_L<8\), its summand is \(O(q^3)\). If \(s_L\ge8\), then \(b_L\le3\): four points of \(U\cap L\) could be joined to four points of \(U\cap L^*\) chosen disjointly, giving \(K_{4,4}\). So the summand is also \(O_\eta(q^3)\) for \(8\le s_L\le(1+\eta/2)q\). All lines up to the threshold contribute \(O_\eta(q^8)\).

### Counting rich lines in their dual planes

Consider a line \(L\) with \(b_L\ge3\) and \(s_L>(1+\eta/2)q\). For large \(q\) it has \(b_L=3\). An affine line \(M\subseteq L^*\) with \(b_M\ge3\) can supply a triple of \(U\cap M\) disjoint from \(U\cap L\), except when \(M=L\) or \(M\) has exactly three selected points and its intersection with \(L\) is one of them. In the former case \(b_M=3\), and in the latter there are only \(O(s_L)\) such \(M\). To see the latter bound, each of the three selected points of \(L\) lies on \(O(s_L)\) lines of \(L^*\) with another selected point.

If \(M\) can supply a disjoint triple and \(s_M\ge8\), form the complete bipartite graph between the triples on \(L\) and \(M\). Choose a fourth vertex on each side, using \(U\cap M^*\) and \(U\cap L^*\), respectively, and avoiding all previously chosen vertices. Each choice has at least eight candidates. This gives \(K_{4,4}-e\), with only the edge joining the two new vertices possibly missing. Thus aside from the \(O(s_L)\) exceptions of size three, every rich \(M\subseteq L^*\) has \(s_M\le7\).

For all affine lines \(M\) in the plane \(L^*\), the sum of \(b_M(b_M-1)\) is \(s_L(s_L-1)\), and the sum of \(b_M\) is \(s_L(q+1)\). Hence the sum of \(b_M(b_M-2)\) on lines with \(b_M\ge3\) is at least \(s_L(s_L-q-2)=\Omega_\eta(s_L^2)\). The exceptional lines of size three contribute only \(O(s_L)\). Assign the remaining weight \(b_M(b_M-2)\) to the corresponding lines \(M\) with \(s_M\le7\).

Each such \(M\) receives weight from at most \(\binom72\) lines \(L\). In fact \(L\subseteq M^*\), and any receiving \(L\) is determined by two of the at most seven points of \(U\cap M^*\). The sum of the weights \(b_M(b_M-2)\) on all rich lines in the ambient space is at most \(n(n-1)\), since any two distinct points of \(U\) determine exactly one affine line. We obtain
\[
 \sum_{\substack{L:\ b_L\ge3\\s_L>(1+\eta/2)q}}s_L^2=O_\eta(n^2)=O_\eta(q^6).
\]
These lines have \(b_L=3\) and \(s_L\le q^2\), so their total contribution to the \(K_{3,3}\) count is \(O_\eta(q^8)\) as well. This contradicts (Q.1).

The ambient matrix estimate applied at \(n=\Theta(q^3)\) and \(n\le(1+o(1))q^3\) gives \(e(G)\le(1/2+o(1))n^{5/3}\). \(\square\)

### A finite-field error bound

In fact \(K_{4,4}-e\)-freeness in this bilinear construction implies
\[
 |U|\le q^3+O(q^{8/3}).
\]
It suffices to consider \(n=(1+\eta)q^3\) with \(0<\eta\le1\) and \(\eta\ge Cq^{-1/3}\), taking an induced subset if needed. The preceding upper count of \(K_{3,3}\) copies, with its dependence on \(\eta\) retained, is \(O(\eta^{-2}q^8)\). In more detail, the number of affine planes of size at most \((1+\eta/2)q\) in \(U\) is \(O(\eta^{-2}q^5)\) by the variance bound. Their inverse dual lines contribute \(O(\eta^{-2}q^8)\). The lines above the threshold have rich-line weight at least a constant times \(\eta s_L^2\) in \(L^*\) after exceptions, since \(\eta q\) tends to infinity. Their contribution is \(O(\eta^{-1}q^8)\) by the weighted sum.

For the lower count, let \(D=n/q\) and use the vector of degree deviations \(\mathbf w=\mathbf d-D\mathbf1\) in the induced simple graph. The same ambient operator estimate as above gives \(\|\mathbf w\|_2=O(q^3)\) and \(\|A_G\|=O(q^2)\). In the first estimate, replacing \(q^3/(q^4-1)\) by \(1/q\) and discarding loops contributes only lower-order terms. With \(X=\{v:d(v)<D/2\}\), this gives \(|X|=O(q^2)\), \(\sum_{v\in X}d(v)=O(q^4)\), and
\[
 \sum_{v\in X}b_v
 \le D\sum_{v\in X}d(v)+|\mathbf1_X^{\mathsf T}A_G\mathbf w|
 =O(q^6),
\]
where \(b_v\) is from Theorem Q. At every other vertex use \((d(v)^3+6t_v)^{1/3}\le d(v)+2t_v/d(v)^2\) in the pointwise inequality there. Summing gives
\[
 \frac{(2e(G))^2}{n}-2e(G)
 \le \sum_v b_v
 \le 2e(G)n^{2/3}+O(q^6)+O(q^{-2})\sum_v t_v .
\]
The ambient edge estimate gives \(2e(G)/n=D+O(q^{3/2})\). Since \(D-n^{2/3}=\bigl((1+\eta)-(1+\eta)^{2/3}\bigr)q^2\) is at least a positive constant times \(\eta q^2\), the last display forces \(\sum_v t_v=\Omega(\eta q^9)\) in the indicated range of \(\eta\). Each \(K_{3,3}\) is counted six times. Comparing with \(O(\eta^{-2}q^8)\) yields \(\eta^3=O(1/q)\), proving the stated bound. \(\square\)

### A sharper error bound from line-plane incidences

In fact \(|U|\le q^3+O(q^{5/2})\) in the same construction. It suffices to prove this for \(n=|U|\) in \([q^3,2q^3]\), taking an induced subset if necessary.

First prune vertices of degree less than \(n/(4q)\), with this threshold fixed at the original order. Only \(O(q^2)\) vertices are pruned. To see this, write \(X\) for the set of deleted vertices. The ambient spectral estimate gives
\[
 \sum_{v\in X}d_G(v)=\frac{n}{q}|X|+O(q^3\sqrt{|X|}),
 \qquad
 e(G[X])\le\frac{|X|^2}{2q}+O(q^{3/2}|X|).
\]
The number of edges lost is the degree sum in the original graph over \(X\) minus \(e(G[X])\). It is at most \(n|X|/(4q)\) by the pruning rule, while \(|X|\le n\). Substitution gives \(q^2|X|=O(q^3\sqrt{|X|})\), so \(|X|=O(q^2)\). In the remaining graph, relabel its vertex set as \(U\) and its order as \(n\). If a triple has a common neighborhood \(S\) of size at least five, every vertex outside the triple has at most two neighbors in \(S\), since otherwise there is a \(K_{4,4}-e\). Summing the minimum degrees over \(S\) gives \(|S|=O(q)\).

Use the affine line-plane duality above. Let \(\mathcal L\) be the set of affine lines \(L\) avoiding zero with \(b_L\ge3\) and \(s_L\ge8\). Every such line has \(b_L=3\) and \(s_L=O(q)\). There are \(O(q|\mathcal L|)\) incidences \(M\subseteq L^*\) with \(L,M\in\mathcal L\). In fact, if the selected triples of \(L,M\) are disjoint, they supply a \(K_{3,3}\) extending to \(K_{4,4}-e\), as in the earlier proof. Otherwise \(M\) contains a selected point of \(L\), and is determined by that point and one other selected point in \(L^*\). There are at most \(3s_L\) possibilities for each \(L\).

The incidence matrix between all affine lines and affine planes in \(\mathbb F_q^4\) has second singular value at most \(\sqrt q(q+1)\). Here is a direct calculation. Split the line and plane vector spaces by additive characters of translations of \(\mathbb F_q^4\). For each character indexed by a linear functional \(\xi\), the normalized character vector for a direction exists precisely when that direction lies in \(\ker\xi\). An affine line lies on exactly one affine plane of each compatible direction through it. The matrix on this character block is thus \(\sqrt q\) times the containment matrix of one-dimensional and two-dimensional directions in \(\ker\xi\). For \(\xi=0\), the row Gram matrix of the latter containment matrix has diagonal \(q^2+q+1\) and all off-diagonal entries one. Away from the constant vector this gives singular value \(\sqrt{q^2+q}\) before multiplication by \(\sqrt q\). For \(\xi\ne0\) the directions lie in a three-dimensional space and the row Gram matrix has diagonal \(q+1\), off-diagonal one and largest eigenvalue \((q+1)^2\). This gives the claimed bound.

The constant-vector incidence density is \(\Theta(q^{-4})\). Apply the singular value estimate to \(\mathcal L\) and \(\{L^*:L\in\mathcal L\}\), which have the same cardinality by duality. The incidence count is at least \(\Omega(q^{-4}|\mathcal L|^2)-O(q^{3/2}|\mathcal L|)\). Its upper bound \(O(q|\mathcal L|)\) therefore yields \(|\mathcal L|=O(q^{11/2})\). In the \(K_{3,3}\) count \(\sum_L\binom{b_L}{3}\binom{s_L}{3}\), the lines in \(\mathcal L\) now contribute at most \(O(q^{17/2})\). The lines with \(s_L\le7\) contribute \(O(qn^2)=O(q^7)\), since \(b_L\le q\) and each pair of points lies on a unique line. Hence the total is \(O(q^{17/2})\).

The pointwise inequality of Theorem Q, using \((d(v)^3+6t_v)^{1/3}\le d(v)+2t_v/d(v)^2\) and the minimum degree after pruning, gives for \(m=e(G[U])\)
\[
 \frac{(2m)^2}{n}-2m
 \le 2m n^{2/3}+O(q^6)+O(q^{-2})\sum_v t_v
 \le 2m n^{2/3}+O(q^{13/2}).
\]
Since \(2m=\Theta(q^5)\) and \(2m/n=n/q+O(q^{3/2})\) by the ambient spectral estimate, it follows that \(n/q-n^{2/3}=O(q^{3/2})\). For \(n\ge q^3\) this gives \(n-q^3=O(q^{5/2})\), and for \(n<q^3\) the bound is already true. Restoring the pruned \(O(q^2)\) vertices completes the proof. \(\square\)

## The fifteen-to-sixteen step on eleven vertices

Take the doubled subdivision \(W_2(K_3)\) with branch vertices \(a,c,d\), and let \(x\) be one of the two internal vertices on the paths between \(c,d\). Add a new length-three path from \(a\) to \(x\), using two fresh vertices. The resulting graph \(H\) has eleven vertices and fifteen edges. We prove
\[
 f(n;11,15)=(1/2+o(1))n^{3/2},\qquad
 f(n;11,16)\ge(0.5180\ldots-o(1))n^{3/2}.
\]
In particular \(15\to16\) is strict for all sufficiently large \(n\).

### A path added to a multiple subdivision

More generally, let \(B\) be a fixed simple graph on \(h\ge3\) vertices with a distinguished edge \(cd\) and a third vertex \(a\) adjacent in \(B\) to at least one of \(c,d\). Let \(t\ge2\), and form \(F\) from \(W_t(B)\) by adding a length-three path with fresh internal vertices between \(a\) and one of the witnesses \(x\) of \(cd\). Then
\[
 \operatorname{ex}(n;F)=\left(\frac{\sqrt{t-1}}2+o(1)\right)n^{3/2}.
\]
The lower bound follows since \(F\) contains \(K_{2,t}\).

**Codegree moments.** Let \(G\) be \(F\)-free. Take a fixed threshold \(K_0>h+t e(B)+3\), and let \(P\) consist of pairs of codegree greater than \(K_0\). For every common neighborhood \(S=N(p)\cap N(q)\), the graph \(P[S]\) contains no \(K_{h+1}\). Such a clique would supply the \(h\) branch vertices and the additional vertex \(b\) of the new path \(a-u-b-x\), using \(p\) as \(x\). All these \(h+1\) vertices are in \(N(p)\), so the necessary edges from \(x\) are present. Fill the remaining subdivision paths and the pair \(ab\) greedily from the heavy codegrees, avoiding all already selected vertices. Thus the same incidence count as in Theorem V bounds \(\sum_{u<v}c(u,v)^2=O_{B,t}(n^2)\) and \(\sum_v d(v)^2=O_{B,t}(n^2)\).

**Many candidate branch embeddings.** Suppose instead that \(2e(G)/n^{3/2}\ge\sqrt{t-1}+\epsilon\) along a sequence. Trim edges at vertices of degree greater than \(C\sqrt n\), with \(C\) large enough to lose at most \(\epsilon n^{3/2}/4\), by the degree moment. Henceforth use this trimmed graph. Let \(R\) consist of pairs of codegree at least \(t\). There must be \(\Omega(n^h)\) copies of \(B\) in \(R\). Otherwise along a subsequence graph removal followed by the weighted partition proof in Theorem V, using the square-sum bound just proved, gives \(2e(G)\le(\sqrt{t-1}+o(1))n^{3/2}\). In this application the proof only uses the square-sum bound and the assumed scarcity of \(B\) in \(R\).

Discard copies of \(B\) with a witness that is a branch vertex or available for two distinct branches' pairs. As in Theorem V these events affect \(o(n^h)\) copies, since they require either a two-edge path among three branch vertices or three branch vertices with a common neighbor. Thus the witness pools for different edges are disjoint and avoid all branch vertices. Choose an arbitrary witness \(x\) of \(cd\) for a retained copy. None of the witnesses of \(cd\) is adjacent to \(a\), since \(ac\) or \(ad\) is an edge of \(B\).

**Avoiding all previously chosen vertices.** We first discard copies where some witness \(z\) of another edge of \(B\) has \(c(x,z)>K\) for some witness \(x\) of \(cd\). Here \(K\) is a sufficiently large fixed constant. If that other edge is disjoint from \(cd\), then fixing \(x,z\) gives at most \(\Delta(G)^4 n^{h-4}=O(n^{h-2})\) choices of the branch vertices. The number of pairs \(x,z\) in question is \(O(n^2/K^2)\). If the edges share an endpoint, that endpoint must be in \(N(x)\cap N(z)\), giving at most \(c(x,z)\Delta(G)^2 n^{h-3}\) choices. Since \(\sum_{c(x,z)>K}c(x,z)=O(n^2/K)\), this second discard costs \(O(n^h/K)\).

We also discard copies where a branch vertex \(z\in N(a)\) has \(c(x,z)>K\) for some witness \(x\) of \(cd\). If \(z=c\) or \(d\), after fixing \(x,z\) the other endpoint of \(cd\) belongs to \(N(x)\) and \(a\) belongs to \(N(z)\). This gives \(O(\Delta(G)^2 n^{h-3})=O(n^{h-2})\) choices. If \(z\) is a branch vertex distinct from \(a,c,d\), then \(c,d\in N(x)\), giving the same bound. This discard costs \(O(n^h/K^2)\). Choose \(K\) so that a positive proportion on the \(n^h\) scale of branch embeddings survives the two discards.

Fix \(L> (h+t e(B))(K+1)\). A retained copy with a witness \(x\) of \(cd\) satisfying \(|N(x)\cap N_R(a)|\le L\) occurs in only \(O(n^{h-1/2})\) branch embeddings. For each \(a,x\), whichever of \(c,d\) is adjacent to \(a\) in \(B\) must be in this set of at most \(L\) vertices. The other endpoint has at most \(C\sqrt n\) choices in \(N(x)\), and the remaining branches have at most \(n^{h-3}\) choices. This accounts for all such embeddings. Hence there is a surviving copy with \(|N(x)\cap N_R(a)|>L\). Choose the witnesses for its \(W_t(B)\) arbitrarily, taking \(x\) as one of the witnesses of \(cd\).

At most \(h+t e(B)\) members of \(N(x)\cap N_R(a)\) are vertices already chosen. An already chosen vertex \(z\) can obstruct a new pair \(a,b\) only if \(z\in N(a)\) and \(b\in N(x)\cap N(z)\). Every such \(z\) has \(c(x,z)\le K\) by the discards and the fact that no witness of \(cd\) belongs to \(N(a)\). Thus at most \((h+t e(B))K\) other choices of \(b\) are obstructed. Since the set has size greater than \(L\), some new \(b\) has an unused common neighbor \(u\) with \(a\). This gives \(a-u-b-x\), producing \(F\) and proving the asymptotic. \(\square\)

### The sixteen-edge lower bound

In a bipartite graph avoiding both \(K_{2,3}\) and the domino, any two distinct four-cycles are edge-disjoint. If they share an edge, a further shared vertex would give \(K_{2,3}\), while otherwise they give a domino. At sixteen edges the graph therefore contains at most four four-cycles. For either part with size \(s\), the sum of the numbers of neighbor pairs over vertices of the other part is at most \(\binom{s}{2}+4\), because pair codegrees are at most two and every pair of codegree two corresponds to one four-cycle.

For eleven vertices, the \(2+9\) and \(3+8\) splits already force \(K_{2,3}\) by the pair capacity \(2\binom{s}{2}\), and the split \(1+10\) cannot have sixteen edges. In the \(4+7\) split, the minimum number of pairs from the seven degrees is \(2\binom32+5\binom22=11>\binom42+4\). In the \(5+6\) split, the minimum is \(4\binom32+2\binom22=14=\binom52+4\). Equality requires four edge-disjoint four-cycles using all sixteen edges, hence all degrees even. Six even degrees summing to sixteen give at least \(2\binom42+4\binom22=16\) pairs, a contradiction. Thus every sixteen-edge bipartite pattern contains \(K_{2,3}\) or the domino. Their lower bounds, together with the quadratic lower bound for nonbipartite patterns, give the stated coefficient. At fifteen edges the four-cycle lower bound is proved in Theorem W. This completes the strict comparison.

## The seventeen-to-eighteen step on twelve vertices

We have \(f(n;12,17)=(1/2+o(1))n^{3/2}\) and \(f(n;12,18)\ge(0.5180\ldots-o(1))n^{3/2}\). The proof gives the same seventeen-edge leading coefficient after any fixed number of leaves are attached, with the corresponding increase in both the number of vertices and the number of edges.

**Upper bound.** Start with \(W_2(K_3)\) and add three vertices \(b,u_1,u_2\) with edges \(au_1,au_2,bu_1,bu_2,bx\), where \(a\) is the third branch vertex and \(x\) is a subdivision witness for \(cd\). This gives twelve vertices and seventeen edges. The preceding path proof applies with two witnesses on the pair \(ab\). In the moment proof a heavy \(K_4\) inside a common neighborhood supplies all branch vertices and \(b\), and its heavy pair \(ab\) supplies both new witnesses. In the embedding proof, \(ab\) lies in \(R\) and has at least two witnesses. The same exclusions of candidates \(b\) ensure that *none* of its common neighbors with \(a\) is among the already chosen vertices. Thus both new witnesses can be chosen. To attach leaves, first discard vertices of degree less than the total pattern order, losing \(O(n)\) edges, and greedily extend the embedded core. The lower coefficient at seventeen edges follows from the \(C_4\)-free pair bound. The splits with smaller part at most four cannot contain seventeen edges with codegrees at most one. In the \(5+7\) split, the seven degrees would contribute at least \(13>\binom52\) neighbor pairs, and in the \(6+6\) split at least \(16>\binom62\). So every bipartite pattern contains a four-cycle, and polarity graphs give the lower bound.

**Classifying the eighteen-edge exception.** Let \(J\) be bipartite with twelve vertices and eighteen edges and avoid both \(K_{2,3}\) and the domino. It has at most four edge-disjoint four-cycles, so for each side of size \(s\) the opposite side contributes at most \(\binom{s}{2}+4\) neighbor pairs. If \(s\le 3\) is the smaller side, the degree sum is impossible or even the capacity \(2\binom{s}{2}\) fails. For \(s=4\) the minimum opposite pair count is \(12>6+4\), and for \(s=5\) it is \(15>10+4\). In the \(6+6\) split the minimum is eighteen on each side, attained only if all six degrees are three. There must therefore be at least three four-cycles. If there are four, only two edges lie outside them, and each side has at most two vertices of odd degree. At least four of its six degrees differ from three. The identity \(\sum_i\binom{d_i}{2}=18+\tfrac12\sum_i(d_i-3)^2\) then gives at least twenty pairs, exceeding the capacity \(15+4\).

If there are three four-cycles, the pair bound is eighteen and all degrees are three. No two of the cycles share a vertex, since they are edge-disjoint. Each cycle occupies one square \(L_i\times R_i\) for \(i=0,1,2\), and the remaining six edges form a matching between the left and right parts, with no edge going from \(L_i\) to \(R_i\). If there are remaining edges in both directions between a pair of squares, those edges together with two square edges form another four-cycle. Thus between any two squares there is at most one direction, and each square still has two incoming and two outgoing matching edges. Up to reversal and relabeling, all remaining edges are the three matchings \(L_i\to R_{i+1}\), with indices modulo three and two edges per matching.

**A construction avoiding the exception.** Take a \(C_4\)-free graph on \(N\) vertices with \((1/2+o(1))N^{3/2}\) edges. Replace each vertex by an independent pair, and each edge by any three of the four edges between its pairs. A four-cycle in the resulting graph must project two opposite vertices to the same base vertex, since the base graph is \(C_4\)-free. Precisely one opposite pair projects this way, since no edge block is complete. In a putative copy of \(J\) two of its three squares must collapse opposite pairs on the same side of the bipartition of \(J\). Suppose it is the left side and the squares are \(i,j\), with the matching directed \(L_i\to R_j\). The two doubled fibers occupied by \(L_i,L_j\) are distinct because the squares are disjoint. The two vertices of \(R_j\) project to distinct common neighbors of these fibers, coming from the matching and the square edges. This gives a four-cycle in the base. For two squares collapsed on the right, use the two vertices of \(L_i\) and the two fibers occupied by \(R_i,R_j\) to give the same contradiction. Thus the construction is \(J\)-free and gives \(\operatorname{ex}(n;J)\ge(3/2^{5/2}-o(1))n^{3/2}\), using \(N=\lfloor n/2\rfloor\) and padding. Every other eighteen-edge pattern is nonbipartite or contains \(K_{2,3}\) or the domino. Their earlier lower bounds complete the comparison. \(\square\)

## The first strict comparison from a cycle-rank bound

The step \(k+1\to k+2\) is strict for \(11\le k\le13\) and \(17\le k\le21\). Within these ranges the exponent gaps are
\[
\begin{array}{c|cc}
k & f(n;k,k+1) & f(n;k,k+2)\\\hline
11,12,13 & O(n^{5/4}) & \Omega(n^{4/3})\\
17,18,19,20,21 & O(n^{7/6}) & \Omega(n^{6/5}).
\end{array}
\]

**Cycle-rank lemma.** If a graph has cycle rank at least three and girth at least \(g\), it has at least \(2g\) edges. First pass to a subgraph of cycle rank exactly three, by keeping a spanning forest and exactly three additional edges. Remove bridges and isolated vertices. If there are two edge-disjoint cycles then the result follows. Otherwise the remaining graph is connected and has no cut vertex, since distinct cyclic components or distinct blocks each supply edge-disjoint cycles. If a vertex \(v\) had four distinct neighbors, take a spanning tree of the graph with \(v\) removed. Its paths can pair those four neighbors by two edge-disjoint paths: the symmetric difference of the paths for an arbitrary pairing has exactly those four odd-degree vertices and is a forest, hence decomposes into two such paths. Attaching their endpoints to \(v\) gives two edge-disjoint cycles. Thus every vertex has degree two or three. Cycle rank three implies \(\sum_v(d(v)-2)=4\), so suppressing degree-two vertices gives a cubic multigraph on four vertices. A loop or pair of parallel edges would be a cycle of at most two edges in this multigraph, leaving cycle rank at least one on deleting those edges. That would lift to two edge-disjoint cycles in the original graph. Hence the suppressed graph is \(K_4\). Its four triangles, lifted through the subdivisions, each have length at least \(g\), and their combined length is twice the number of edges. This proves the lemma.

For the upper bounds take \(\theta_{4,3}\) on eleven vertices or \(\theta_{6,3}\) on seventeen vertices, with paths of length four or six, respectively, and attach a pendant path to use the required \(k\) vertices. The resulting pattern has \(k+1\) edges. The Faudree–Simonovits theta bound and Lemma 1 give the two upper estimates. A pattern on \(k\) vertices with \(k+2\) edges has cycle rank at least three. In the first range \(k+2<16\), so any bipartite pattern has an even cycle of length at most six. In the second range \(k+2<24\), so it has one of length at most ten. The incidence graphs of [generalized quadrangles and hexagons](https://www.combinatorics.org/files/Surveys/ds16/ds16v2-2011.pdf#page=14) give the asserted lower bounds by avoiding all of the respective short cycles. The hexagon graphs have order \(\Theta(q^5)\), degree \(q+1\) and girth twelve, and the quadrangle graphs have order \(\Theta(q^3)\), degree \(q+1\) and girth eight. In both cases powers of two and padding with isolates suffice for a bound at every large order. Nonbipartite patterns have quadratic lower bounds. This proves the strict steps. \(\square\)

### Cycle rank four

A graph of cycle rank at least four and girth at least \(g\) has at least \(9g/4\) edges. Consequently the step \(k+2\to k+3\) is strict for \(k=14,22,23\). Use \(\theta_{4,4}\) on fourteen vertices for the first case and \(\theta_{6,4}\) on twenty-two vertices for the other two, attaching a leaf when \(k=23\). Because \(k+3\) is less than \(9g/4\) for \(g=8,12,12\), respectively, the preceding short-cycle lower bounds again exceed the theta upper bounds.

To prove the rank-four bound, reduce to cycle rank four as before. The argument works with nonnegative edge lengths and with loops and parallel edges, as long as all cycles have length at least \(g\). For rank one the total length is at least \(g\). For rank two, add the lengths of the three nonzero cycle-space elements. Each is a union of cycles and has length at least \(g\), and each edge is counted at most twice. This gives \(3g/2\).

Remove bridges, suppress vertices of degree two, and replace each vertex of degree \(d>3\) with a path of \(d-2\) vertices joined by zero-length edges. Assign the incident edges so that every new vertex has degree three. After contraction of the new edges a simple cycle projects to a nonempty closed trail in the original graph, so it retains length at least \(g\). Total length and cycle rank are unchanged by suppression and splitting. If the resulting cubic multigraph has a bridge then the two components on deleting it have positive cycle ranks summing to four. Nonempty components that were already disconnected can be treated the same way. Splits into ranks two and two give total length at least \(3g\). For a split into one and three the rank-three part has length at least \(2g\): after discarding any bridges it is either split into lower positive ranks or it reduces to a cubic multigraph of order four. In the latter case a loop or parallel pair and a remaining cycle give \(2g\), while for \(K_4\) the four triangles give \(2g\) as above.

The connected bridgeless rank-four case is a cubic multigraph on six vertices. It has no loop since the other edge at a vertex with a loop would be a bridge. If it has two parallel edges, their cycle uses length at least \(g\), and what remains has rank at least two and length at least \(3g/2\). Otherwise the graph is simple. Its complement is either a six-cycle or a pair of triangles, so the graph is the triangular prism or \(K_{3,3}\). In \(K_{3,3}\) each edge belongs to four of the nine four-cycles, giving the bound \(9g/4\). In the prism let \(U\) be the sum of the lengths on its two triangles and \(V\) the sum on its three other edges. The two triangles give \(U\ge2g\), while the three rectangular faces give \(U+2V\ge3g\). Thus \(U+V\ge5g/2\). This proves the rank-four bound. \(\square\)

### Cycle rank five

A graph of cycle rank at least five and girth at least \(g\) has at least \(8g/3\) edges. Consequently \(f(n;17,20)=o(f(n;17,21))\) and \(f(n;27,30)=o(f(n;27,31))\).

As in the rank-four proof, pass to rank five and work on cubic multigraphs with nonnegative edge lengths and every cycle of length at least \(g\). A bridge or a disconnected split gives at least \(g+9g/4\) or \(3g/2+2g\) from the earlier rank bounds. A loop in a connected cubic multigraph gives a bridge unless the whole component is the loop. If there is a double edge, its cycle takes length at least \(g\). In the connected bridgeless case remove its two ends and their four incident edges. The remainder stays connected, since otherwise the two attachments to the double edge would be bridges. It has rank three and length at least \(2g\).

In the simple case, contract a triangle of length \(T\ge g\) if one exists. For its vertices \(i,j\) let \(d_{ij}\) be the shorter of the two triangle distances. Put length \((d_{ij}+d_{ik}-d_{jk})/2\) on the attachment at vertex \(i\), in addition to its original length, where \(j,k\) are the other two vertices. This preserves the shortest lifted length of a cycle using any two attachments. All other cycle lengths are unchanged. The new rank-four graph has length at most the old length minus \(T/2\), since the lengths added sum to \(\frac12\sum_{i<j}d_{ij}\le T/2\). The old length was therefore at least \(9g/4+g/2\).

A triangle-free simple cubic graph of order eight must have a four-cycle. Otherwise the vertices within distance two of any vertex would number at least \(1+3+6=10\). The other four vertices induce a triangle-free graph with four edges, because each vertex of the first cycle has one edge to the rest. They therefore induce another four-cycle, and the remaining edges are a perfect matching between the two cycles. The oppositions on the first cycle are carried by the matching either to the oppositions on the second or to one of the two other pairings of its vertices. Those two pairings are interchanged by a rotation. Thus there are two graphs up to isomorphism, the cube and the eight-cycle with four opposite chords. The latter has the two disjoint four-cycles \((0,1,5,4)\) and \((2,3,7,6)\), whose matching does not preserve opposition.

For the cube, counting the six faces with weight \(1/2\) gives total cycle weight \(3\) and counts every edge once. For the eight-cycle with opposite chords, count the four cycles \((i,i+1,i+5,i+4)\) for \(0\le i<4\) with weight \(1/3\), and the eight cycles \((i,i+1,i+2,i+3,i+4)\) with weight \(1/6\), modulo eight. Each perimeter edge is counted with total weight \(1/3+4/6=1\), and each chord with weight \(2/3+2/6=1\). The total cycle weight is \(8/3\). This proves the girth bound in every case.

At \(k=17\) take \(\theta_{4,5}\) as the twenty-edge pattern, and at \(k=27\) take \(\theta_{6,5}\) as the thirty-edge pattern. Their upper bounds are \(O(n^{5/4})\) and \(O(n^{7/6})\), respectively. At the next edge counts, a bipartite pattern has rank at least five and either a cycle of length at most six for \(k=17\), since \(21<8\cdot8/3\), or at most ten for \(k=27\), since \(31<8\cdot12/3\). The generalized-quadrangle and generalized-hexagon constructions above give the larger lower bounds \(\Omega(n^{4/3})\) and \(\Omega(n^{6/5})\). Nonbipartite patterns again have quadratic lower bounds. \(\square\)

## The sixteen-to-seventeen step on nine vertices

Let \(J=K_{4,5}-M_4\), where the four removed edges form a matching. Then \(\operatorname{ex}(n;J)=o(n^{5/3})\). The earlier nine-vertex classification and Brown's construction give
\[
 f(n;9,16)=o(f(n;9,17)),\qquad f(n;9,17)=\Theta(n^{5/3}).
\]

### An unbalanced incidence-graph bound

Fix \(r\ge2\), and let \(\mathcal B\) be a fixed simple \(r\)-uniform hypergraph with at least one edge. Write \(I(\mathcal B)\) for its bipartite incidence graph, with one witness vertex for each hyperedge. Take host parts of sizes \(m,N\), with the vertex side of \(\mathcal B\) required to embed in the part of size \(m\). If \(m,N\to\infty\) with \(N=o(m^r)\), the maximum number of edges in a host avoiding this oriented incidence graph is
\[
 o\bigl(m N^{1-1/r}\bigr).
\]

**Moment bound.** Let \(\mathcal R_K\) be the \(r\)-graph of \(r\)-sets in the \(m\)-vertex part that have at least \(K\) common witnesses, where \(K>e(\mathcal B)\) is fixed. It contains no \(\mathcal B\), since otherwise distinct witnesses could be chosen greedily. In particular it excludes the complete \(r\)-graph on \(h=v(\mathcal B)\) vertices. In any set of size at least \(h\), a positive fraction of the \(r\)-sets are absent from \(\mathcal R_K\): count \(h\)-sets, each of which contains an absent \(r\)-set. Thus for a witness vertex \(b\) of degree \(d_b\) in the \(N\)-vertex part,
\[
 e(\mathcal R_K[N(b)])\le (1-\xi)\binom{d_b}{r}+O_{\mathcal B}(1)
\]
for a fixed \(\xi>0\). Summing over \(b\) counts the incidences of high-codegree \(r\)-sets with their witnesses. The \(r\)-sets outside \(\mathcal R_K\) contribute at most \((K-1)\binom mr\) further incidences. Therefore \(\sum_b\binom{d_b}{r}=O_{\mathcal B}(m^r+N)\), and also \(\sum_b d_b^r=O_{\mathcal B}(m^r+N)\).

**Trimming and removal.** Suppose \(e(G)\ge\epsilon m N^{1-1/r}\) along a sequence. Remove the edges at right vertices of degree greater than \(L m N^{-1/r}\), with \(L\) a sufficiently large fixed constant. The loss is at most
\[
 \frac{\sum_b d_b^r}{(L m N^{-1/r})^{r-1}}
 =O_{\mathcal B}\bigl(L^{1-r}m N^{1-1/r}\bigr),
\]
since \(N=o(m^r)\). So the graph still has a positive constant times \(m N^{1-1/r}\) edges. In the trimmed graph \(\sum_b d_b^{r+1}=O_{\mathcal B,L}(m^{r+1}N^{-1/r})=o(m^{r+1})\). Let \(\mathcal R\) be the \(r\)-graph of \(r\)-sets with any witness. An apparent embedding of \(\mathcal B\) in \(\mathcal R\) yields \(I(\mathcal B)\) unless two distinct hyperedges share a witness. Such an event requires at least \(r+1\) branch vertices in one neighborhood. When \(h\ge r+1\), there are at most \(O_{\mathcal B}(m^{h-r-1}\sum_b d_b^{r+1})=o(m^h)\) such apparent embeddings. When \(h=r\), the bound follows directly since \(I(\mathcal B)\) is a star.

By the [hypergraph removal lemma](https://www.math.uni-hamburg.de/home/schacht/2009/gen_removal.pdf#page=2), delete \(o(m^r)\) hyperedges from \(\mathcal R\) to make it \(\mathcal B\)-free. Call \(r\)-sets of codegree between one and \(K-1\) light. In each large \(N(b)\), a fixed small \(s\)-set contains a complete \(r\)-graph on \(h\) vertices all of whose edges are light, for an \(s\) depending only on \(r,h\). This is the finite hypergraph Ramsey theorem applied to the light and high-codegree coloring. A high-codegree complete \(r\)-graph on \(h\) vertices would contain \(\mathcal B\), so only the light option is possible. Averaging over \(s\)-sets gives \(\Omega_{\mathcal B}(d_b^h)\) light complete \(r\)-graphs on \(h\) vertices for each \(d_b\ge s\). Each requires a deletion, and any one deleted \(r\)-set hits at most \(O_{\mathcal B}(d_b^{h-r})\) of them. Therefore at least \(\Omega_{\mathcal B}(d_b^r)\) light sets must be removed inside \(N(b)\) for such \(b\).

Each deleted light set occurs in at most \(K-1\) witness neighborhoods. Summing yields \(\sum_b d_b^r=o(m^r)+O_{\mathcal B}(N)=o(m^r)\), contradicting the lower bound \(e(G)^r/N^{r-1}=\Omega(m^r)\). This proves the unbalanced bound. \(\square\)

### Applying the bound to the cone over the cube

The cube is \(I(\mathcal B)\) for the complete three-uniform hypergraph on four vertices. In \(J\), one column is complete to the four cube rows, and deleting it leaves the cube. If an \(n\)-vertex \(J\)-free graph has at least \(\epsilon n^{5/3}\) edges, take a bipartite cut retaining at least half the edges, then prune vertices of degree less than \(\epsilon n^{2/3}/4\). There are still edges. For a remaining vertex \(v\), take its neighborhood as the left part of size \(m\ge\epsilon n^{2/3}/4\), and use the vertices in the same part as \(v\), excluding \(v\), on the right. Pad this right side to \(N=n\). The link has at least \(m(\epsilon n^{2/3}/4-1)\) edges. It must be cube-free, since a cube in this link together with \(v\) would give \(J\). But \(N=o(m^3)\), so the unbalanced bound gives \(o(m n^{2/3})\) edges, a contradiction. The lower estimate at seventeen edges was proved above. \(\square\)

### Adding universal witnesses to incidence graphs

The same bound applies more generally to the following construction. Let \(r\ge3\), let \(\mathcal B\) be any fixed simple \(r\)-uniform hypergraph, and add \(s\) further witnesses to \(I(\mathcal B)\), each joined to every branch vertex, with \(0\le s\le r-2\). For the resulting \(F\),
\[
 \operatorname{ex}(n;F)=o(n^{2-1/r}).
\]
If \(s=0\), use a bipartite cut and the unbalanced lemma with both sides padded to size \(n\). Otherwise suppose an \(F\)-free graph has at least \(\epsilon n^{2-1/r}\) edges. Take a bipartite cut and prune low-degree vertices as above to leave minimum positive degree \(\delta n^{1-1/r}\) and \(\Omega_\epsilon(n^{2-1/r})\) edges. Counting \(s\)-sets inside the neighborhoods of vertices in one part gives \(\Omega_{\epsilon,s}(n^{s+1-s/r})\) incidences, since each positive degree \(d\) contributes \(\binom ds=\Omega_{\epsilon,s}(d n^{(s-1)(1-1/r)})\). There are at most \(\binom ns\) distinct \(s\)-sets, so one has \(m=\Omega_{\epsilon,s}(n^{1-s/r})\) common neighbors. The link between them and the opposite part, excluding the fixed \(s\) vertices, has at least \(m(\delta n^{1-1/r}-s)\) edges. Since \(m^r=\Omega_{\epsilon,s}(n^{r-s})\) and \(r-s\ge2\), this link contains the oriented \(I(\mathcal B)\) by the unbalanced lemma. The fixed vertices supply the new witnesses. \(\square\)

The classification of the sixteen-edge patterns on nine vertices now gives \(f(n;9,16)=\operatorname{ex}(n;J)\) for all sufficiently large \(n\). The other bipartite candidates contain \(K_{3,3}\).

On ten vertices this argument also gives \(f(n;10,18)=o(n^{5/3})\). To construct the pattern, add a degree-two witness to the cone over the cube. Its four original branches and one extra branch support four distinct triples from the cube, and a fifth triple consisting of the new witness's two neighbors together with the extra branch. Add the universal witness to all five branches and then omit the extra branch. The ten-vertex graph obtained this way has eighteen edges and is a subgraph of a graph covered by the preceding universal-witness bound with \(r=3\) and \(s=1\). In comparison, every twenty-one-edge bipartite pattern on ten vertices contains \(K_{3,3}\). The possible splits are \(3+7,4+6,5+5\). The first is complete. In the second one can remove a row incident with a missing edge if any, then remove at most two columns containing the remaining missing edges. In the third one can remove two rows covering at least two of the four missing edges, then remove at most two columns. Thus \(f(n;10,18)=o(f(n;10,21))\).

## Induced subgraphs of projective polarity graphs

Let \(\pi\) be any polarity of \(\operatorname{PG}(4,q)\), and join distinct points when each lies in the polar hyperplane of the other. If the induced subgraph on \(U\) is \(K_{4,4}-e\)-free, then \(|U|\le q^3+O(q^{5/2})\). In particular, at orders \(|U|=\Theta(q^3)\) the leading edge coefficient is at most \(1/2\). Within this class of induced subgraphs, avoidance of \(K_{4,4}-e\) is equivalent to avoidance of \(K_{4,4}-M_2\).

For the equivalence, take the four full vertices of a copy of \(K_{4,4}-M_2\). Let \(L\) be the line through its two full rows and \(M\) the line through its two full columns. The two sides lie in the polar planes \(M^\pi,L^\pi\), respectively. For a row \(x\in M^\pi\setminus L\), its polar hyperplane intersects \(L^\pi\) exactly in \(M\): it contains \(M\), and it cannot contain all of \(L^\pi\) since \(x\notin L\). Rows in \(L\) are adjacent to every distinct vertex in the column plane. Thus among distinct cross pairs in these planes an edge is present precisely when the row lies in \(L\) or the column lies in \(M\). If the remaining two rows and two columns span a matching, there are at least three edges in their \(2\times2\) block, proving the equivalence.

The proof of the sharper error bound for the affine construction applies with projective lines and planes. Here are the needed spectral estimates. Include loops at the absolute points in the ambient adjacency matrix \(A\). Each polar hyperplane has \(q^3+q^2+q+1\) points. Two distinct polar hyperplanes meet in a plane of \(q^2+q+1\) points, so \(A^2=q^3I+(q^2+q+1)J\), where \(J\) is the all-ones matrix. The nonconstant operator norm is therefore \(q^{3/2}\), and the constant density differs from \(1/q\) by \(O(q^{-5})\). Removing the loops changes each degree by at most one. The same pruning argument at \(|U|\in[q^3,2q^3]\) discards only \(O(q^2)\) vertices and gives minimum degree \(\Omega(q^2)\).

Write \(I_{LP}\) for line-plane incidence and \(I_{pL}\) for point-line incidence. Two distinct lines lie in a common plane exactly when they intersect, and that plane is unique. Consequently \(I_{LP}I_{LP}^{\mathsf T}=q^2I+I_{pL}^{\mathsf T}I_{pL}\). Two distinct points determine one line, and a point is on \(q^3+q^2+q+1\) lines. This gives \(I_{pL}I_{pL}^{\mathsf T}=(q^3+q^2+q)I+J\). In particular the second singular value of \(I_{LP}\) is \(\sqrt q(q+1)\). The density of line-plane incidence is \(\Theta(q^{-4})\), since each line is in \(q^2+q+1\) planes and there are \(\Theta(q^6)\) planes.

Every \(K_{3,3}\) has a collinear side because three noncollinear points have a polar line as their common-neighbor subspace. Duality gives a bijection from lines to planes. After the pruning, any triple has \(O(q)\) common neighbors by the same minimum-degree argument as in the affine case. If a line has at least three selected points and its polar plane has at least eight, the line has exactly three selected points, or it would yield a \(K_{4,4}\). For two such lines with one in the other's polar plane, their selected triples must intersect, or they extend to \(K_{4,4}-e\). Thus the same incidence count bounds the number of these lines by \(O(q^{11/2})\), and the same split into polar planes with at most seven or at least eight selected points bounds the number of \(K_{3,3}\) copies by \(O(q^{17/2})\). Applying (Q.1) in its pointwise form and solving for \(|U|\) as in the affine case gives the asserted error. \(\square\)

For example, on any selected set of points \((x,a)\in\mathbb F_q^3\times\mathbb F_q\) with the relation \(B(x,y)=a+b\) for a nondegenerate symmetric \(B\), use the projective chart \([x:a:1]\) and the form \(B(x,y)-au-bt\) on vectors \((x,a,t),(y,b,u)\). This includes odd-characteristic distance rules in which \(Q(x-y)\) is the sum of one offset assigned to each endpoint. The bound allows arbitrary choices of the vertices and offsets in that relation.

## An edge-deletion obstruction for quadratic distance layers

Fix \(r\ge2\). For odd prime powers \(q\), take \(r\) layers each consisting of \(\mathbb F_q^3\). Fix a nondegenerate ternary quadratic form \(Q\) and nonzero distance parameters \(s_{ij}=s_{ji}\) for two layers \(i,j\), allowing \(i=j\). In the host graph, join distinct vertices \((i,x),(j,y)\) when \(Q(x-y)=s_{ij}\). Any spanning subgraph without \(K_{4,4}-e\) has at most
\[
 \frac{3r}{4}q^5+O_r(q^4)
\]
edges. Consequently its leading edge coefficient at order \(n=rq^3\) is at most \(3/(4r^{2/3})<1/2\). The parameters and the form may vary with \(q\). The same bound holds when the subgraph is only required to avoid \(K_{4,4}\).

**A complete bipartite subgraph with two columns per layer.** Fix a row layer \(i\) and a vector \(v\) with \(Q(v)\ne0\). Let \(v^\perp\) denote the orthogonal complement for the polar form of \(Q\). There is an \(h\ne0\) such that all the numbers \((s_{ij}-h)/Q(v)\) are nonzero squares for sufficiently large \(q\). Indeed, with \(r'\) distinct distance parameters in row \(i\), expand the product of the \(r'\) factors \((1+\chi((s_{ij}-h)/Q(v)))/2\), where \(\chi\) is the quadratic character. Excluding \(h=0\) and the parameters costs \(O_r(1)\). Each nonempty character product has a squarefree polynomial with distinct roots, so the [Weil character-sum bound](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35) gives \(q/2^{r'}+O_r(\sqrt q)\) admissible values.

Choose \(a_j\ne0\) with \(a_j^2=(s_{ij}-h)/Q(v)\). Take as rows the \(C\) vertices \((i,z)\) with \(z\in v^\perp\) and \(Q(z)=h\). The binary restriction is nondegenerate. It is a scalar multiple of either a split product or a quadratic extension norm, so \(C=q-1\) or \(q+1\), respectively. The two columns in layer \(j\) have coordinates \(\pm a_jv\). These are distinct within each layer and outside the row set. All \(2rC\) possible edges are present in the host, since \(Q(z\pm a_jv)=h+a_j^2Q(v)=s_{ij}\).

**Averaging over the host.** In a \(K_{4,4}\)-free subgraph at most \(3\binom{2r}{4}\) rows of this block retain four or more edges, since each four columns have at most three common rows. The block therefore retains at most \(3C+O_r(1)\) edges. Apply all translations and all orthogonal transformations simultaneously to the coordinates in every layer. For fixed \(i,j\), this action is transitive on oriented host edges from layer \(i\) to layer \(j\). To check transitivity on possible difference vectors \(u,w\) of the same nonzero norm, reflect in \(u-w\) if this difference has nonzero norm. If \(u\ne w\) and the difference has zero norm, then \(Q(u+w)=4Q(u)\ne0\), so the reflection in \(u+w\) followed by central inversion works. Translation then fixes the initial coordinate. Thus if \(\rho_{ij}\) is the retained fraction of oriented edges of type \(i\) to \(j\), the mean block edge count over this action is \(2C\sum_j\rho_{ij}\). It follows that \(\sum_j\rho_{ij}\le 3/2+O_r(1/q)\).

Each oriented class in the host has size \(q^5+O(q^4)\). For this estimate diagonalize the ternary form and slice by one coordinate. In all but at most two slices the corresponding binary level is nonzero and has \(q\pm1\) points as above. The remaining zero levels contain at most \(2q\) points each. Summing the retained sizes over ordered \(i,j\) counts every edge twice, giving the claimed bound. \(\square\)

### A full layer with a partial second layer

In the same distance model with two layers, keep all of the first layer's vertices and any \(\alpha q^3\) vertices of the second, where \(0\le\alpha\le1\) may depend on \(q\). Allow arbitrary deletions of edges. A \(K_{4,4}\)-free result has at most
\[
 \left(\frac12+\frac34\alpha+\frac18\alpha^2+o(1)\right)q^5
 \le \left(\frac12+o(1)\right)((1+\alpha)q^3)^{5/3}
\]
edges. This rules out an improvement by partial duplication even when the old layer's edges are altered to accommodate the new vertices.

**Chords common to two concentric spheres.** For a nonzero radius \(r\), write \(S_r=\{z:Q(z)=r\}\). For points \(m+v,m-v\in S_r\), put \(d=Q(v)\). Their chord contains a corresponding pair on \(S_t\) whenever \(d\ne0\) and \(d(t-r+d)\) is a nonzero square. Indeed the midpoint satisfies \(Q(m)=r-d\) and \(m\perp v\), so the other pair is \(m\pm a v\) with \(a^2=(t-r+d)/d\). This is a bijection on eligible unordered pairs, with inverse interchanging \(r,t\). In any translate of both spheres the rule depends only on the original pair and the radii, since the common midpoint and half-difference are computed in the same coordinates.

Let \(\Gamma_{rt}\) be the graph of eligible pairs on \(S_r\). For arbitrary \(V\subseteq S_r\), uniformly in the two radii,
\[
 e(\Gamma_{rt}[V])\ge \frac14|V|^2-O(q^{7/4}|V|).
 \tag{1}
\]
If \(r=t\), the only excluded distinct pairs have \(Q(v)=0\), with \(O(q)\) possibilities at any vertex by the nondegenerate binary restriction on its orthogonal complement. If \(r\ne t\), the degree is \(q^2/2+O(q)\): for fixed \(y\in S_r\), each level of \(B(y,z)\) on the sphere has \(q\pm1\) points except for at most two levels with \(O(q)\) points. Here \(B\) is the polar form of \(Q\). Eligibility at \(z\) is the nonzero-square condition on \(g(b)=d(d+t-r)\) with \(b=B(y,z)\) and \(d=(2r-b)/4\). The quadratic character sum for this squarefree polynomial gives \(q/2+O(1)\) eligible values of \(b\).

For two points \(y_1,y_2\) spanning a nondegenerate plane, put \(b_i=B(y_i,z)\). The number of \(z\in S_r\) with prescribed \((b_1,b_2)\) is \(1+\chi(h(b_1,b_2))\), where \(h\) is the remaining level of the quadratic form after orthogonal projection onto that plane, scaled by the nonzero norm of a basis of its orthogonal complement. As a polynomial in \(b_2\), \(h\) is quadratic with nonzero leading coefficient. Its discriminant vanishes at at most two values of \(b_1\), since the first projection constraint leaves a line in the plane and the tangent levels have \(b_1^2=4r^2\). Expanding the two square indicators, the term from the constant one gives \(q^2/4+O(q)\). In the term containing \(\chi(h)\), sum over \(b_2\) first. Except at \(O(1)\) values of \(b_1\), neither \(h\) nor \(h g(b_2)\) is a square up to a scalar. For the latter condition to fail, the two distinct roots of \(g\) would both have to be roots of \(h\). At a fixed root of \(g\), \(h\) is a nonzero quadratic in \(b_1\), because \(y_2\) has nonzero norm. The [Weil character-sum bound](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35) bounds the remaining contribution by \(O(q^{3/2})\), with the excluded zeros of the indicators costing \(O(q)\). Thus the codegree is \(q^2/4+O(q^{3/2})\). For each \(y_1\), the exceptional \(y_2\) with degenerate span number only \(O(q)\): they satisfy \(B(y_1,y_2)=\pm2r\) and belong to a translate of the zero level in a nondegenerate binary plane. Subtracting \(J/2\) from the adjacency matrix of \(\Gamma_{rt}\), the square of the resulting symmetric matrix has absolute row sums \(O(q^{7/2})\) by the degree and codegree estimates. Its operator norm before squaring is \(O(q^{7/4})\), proving (1).

**Charging missing edges.** Fix a layer for a row vertex \(x\) and call the other two roles its targets, one in each layer. Among the target sphere at radius \(r\), let \(b_x\) be the number of retained neighbors. Let \(L_x\) count all points of the ambient target sphere at radius \(t\) that are missing as neighbors, including vertices deleted from that target. An eligible chord of retained neighbors at radius \(r\) either has both mates retained at radius \(t\), or is charged to a missing mate. Each missing mate is on at most \(b_x/2\) such chords. The line through that mate and one radius-\(r\) endpoint determines the second endpoint uniquely, so the pairs charged to that mate are disjoint. If \(m_x\) is the number with both mates retained, (1) gives
\[
 m_x\ge \frac14 b_x(b_x-2L_x)-O(q^{7/4}b_x).
\]
Over row vertices in the fixed layer, \(\sum_xm_x=O(q^6)\). Each unordered pair in the radius-\(r\) layer determines its potential mates independently of the row vertex. The resulting four columns have at most three common row neighbors. Therefore \(\sum_x(b_x-2L_x)_+=O(q^{19/4})\). In fact with a sufficiently large fixed \(C\), the nonnegative part of \(b_x-2L_x-Cq^{7/4}\) has square at most \(4m_x\), and Cauchy's inequality then gives the claim.

**Combining the targets.** Write the retained cross edge count as \(c q^5\), and the two internal counts as \((1/2-\Delta)q^5\) and \(s q^5\), in order. The sphere size estimate gives \(c\le\alpha+O(q^{-1})\). Take rows in the first layer, with \(b_x\) counting cross neighbors. The preceding missing-edge bound gives \(c\le4\Delta+o(1)\). Apply it again with rows in the second layer, now taking \(b_x\) to count internal neighbors and the missing mates in the full first layer. This gives \(s\le\alpha-c+o(1)\).

The internal distance graph in a subset of size \(\alpha q^3\) of a layer has \(s\le\alpha^2/2+o(1)\). For this estimate, diagonalize the ternary form. Fourier eigenvalues of a nonzero-radius sphere at nontrivial additive characters are \(O(q^{3/2})\): expand the equality of the norm to the radius by additive character orthogonality, and bound the product of three quadratic Gauss sums by \(q^{3/2}\) in each nonzero term. The constant term has eigenvalue \(q^2+O(q)\), so summing on the selected set gives the assertion.

The total coefficient is now at most \(1/2+(3/4)c+\min\{\alpha-c,\alpha^2/2\}+o(1)\). The maximum in \(c\) occurs at \(c=\alpha-\alpha^2/2\) and gives the claimed coefficient. Finally, the second derivative of \((1+\alpha)^{5/3}/2\) on \([0,1]\) is at least \((5/9)2^{-1/3}>1/4\), and its derivative at zero is \(5/6\). This proves the last comparison. \(\square\)

## An induced-subgraph obstruction for affine neighborhoods

Let \(V\) be a vector space over \(\mathbb F_3\) of order \(M\to\infty\). Suppose a symmetric relation on \(V\) has affine fibers \(S_x=\{y:x\sim y\}\), with empty fibers allowed. Its simple graph has the edges of the relation between distinct vertices. Suppose that \(|S_x\cap S_y|\le C M^{1/3}\) for every distinct \(x,y\), where \(C\) is fixed. For any \(U\subset V\), if the simple graph induced by \(U\) is \(K_{4,4}-e\)-free then it has \(o(M^{5/3})\) edges. This applies to vertex restrictions of symmetric affine-bilinear equations in characteristic three, with the stated pair-codegree bound.

For an affine line \(L\), write \(S_L=\bigcap_{x\in L}S_x\). It is affine or empty, and equals \(S_x\cap S_y\) for any two distinct points \(x,y\) of \(L\). Indeed, symmetry and the affine fiber property imply that a point related to two points of \(L\) is related to all of \(L\). Call \(L\) rich if all three of its points belong to \(U\).

We use the following consequence of [Meshulam's cap-set bound](https://www.sciencedirect.com/science/article/pii/0097316595900241). For each fixed \(\eta>0\), a subset of density at least \(\eta\) in a large affine space of size \(P\) over \(\mathbb F_3\) contains \(\Omega_\eta(P^2)\) lines. Choose a fixed dimension in which every set of density at least \(\eta/2\) contains a line. A uniform random affine subspace of that dimension has expected subset density at least \(\eta\), so a positive proportion have density at least \(\eta/2\). The affine group is transitive on lines, and the subspace contains a fixed number of lines, which gives the claimed count by averaging.

Write \(D=M^{1/3}\). If the graph induced by \(U\) has at least \(\epsilon M^{5/3}\) edges, counting wedges gives \(\sum_{\{x,y\}\subset U}|S_x\cap S_y\cap U|=\Omega_\epsilon(M^2 D)\). Since the summands are bounded by \(CD\), at least \(\Omega_{\epsilon,C}(M^2)\) pairs have \(\Omega_\epsilon(D)\) common neighbors in \(U\). Their common fibers have density bounded below in \(U\), in the sense that a positive fraction of each fiber lies in \(U\). Thus each pair sees \(\Omega_{\epsilon,C}(D^2)\) rich lines in its common fiber. Double counting gives
\[
\sum_{L\ {\rm rich}}\binom{|S_L\cap U|}{2}=\Omega_{\epsilon,C}(M^2D^2).
\]
There are \(O(M^2)\) lines total and every term is \(O_C(D^2)\). Hence there are \(\Omega_{\epsilon,C}(M^2)\) rich lines \(L\) with \(|S_L\cap U|=\Omega_{\epsilon,C}(D)\). Each has \(\Omega_{\epsilon,C}(D^2)\) rich lines \(L'\subset S_L\), by the same density argument. At most \(O_C(D)\) lines in \(S_L\) meet \(L\), so there are \(\Omega_{\epsilon,C}(M^2 D^2)\) such ordered pairs of disjoint rich lines.

For each such pair, \(L\subset S_{L'}\) by symmetry. If \(|S_{L'}\cap U|\ge8\), choose one extra vertex in \(S_{L'}\cap U\) and then one in \(S_L\cap U\), distinct from each other and from the six vertices of the two lines. These eight vertices give \(K_{4,4}-e\). If that pattern is absent, each \(L'\) can therefore receive only \(O(1)\) lines \(L\), as \(|S_{L'}\cap U|\le7\). This bounds the total by \(O(M^2)\), a contradiction. \(\square\)

## Two sufficient conditions for a failure of strictness

If a minimizer at a fixed admissible \((k,l)\) with \(l+1\le\lfloor k^2/4\rfloor\) can be chosen with at least two isolated vertices for an unbounded sequence of \(n\), then strict monotonicity fails at that step. Indeed some fixed \(l\)-edge pattern \(H\) with no isolated vertices and at most \(k-2\) vertices attains the minimum after padding along an unbounded subsequence. It contains a cycle because \(l>k\), so \(\operatorname{ex}(n;H)/n\to\infty\) by the random deletion lower bound. Every graph with more than \(\operatorname{ex}(n;H)\) edges contains \(H\) and an edge disjoint from that copy, since only \(O_H(n)\) edges can meet its vertices. Hence \(\operatorname{ex}(n;H\cup K_2)=\operatorname{ex}(n;H)\) for all sufficiently large \(n\). Pad \(H\cup K_2\) up to \(k\) vertices to conclude \(f(n;k,l+1)=f(n;k,l)\) on the subsequence.

There is a corresponding test with one isolated vertex if the same padded pattern \(H\) is a minimizer for all sufficiently large \(n\). Fix \(D>k\) and let \(n\) range over strict record values of \(\operatorname{ex}(n;H)-Dn\). These exist without bound since \(\operatorname{ex}(n;H)/n\to\infty\). Any graph with more than \(\operatorname{ex}(n;H)\) edges at such an order can be pruned to minimum degree at least \(D\) while still carrying more than \(\operatorname{ex}(m;H)\) edges at its remaining order \(m\). Indeed, deleting \(n-m\) vertices costs fewer than \(D(n-m)\) edges, and the record property gives \(\operatorname{ex}(n;H)-D(n-m)\ge\operatorname{ex}(m;H)\). A copy of \(H\) extends to \(H\) with a new leaf at any chosen root. Thus the two forbidden graphs have equal extremal numbers at the record orders, giving a counterexample at \((k,l)\). Neither criterion supplies an exact minimizer with the necessary isolates.

## Bounded cost of pendant extensions and an induced-matching gap

If \(F\) is connected and contains a cycle, and \(F^+\) is obtained from \(F\) by adding a fixed sequence of leaves, then
\[
 0\le \operatorname{ex}(n;F^+)-\operatorname{ex}(n;F)=O_{F^+}(1).
\]
Put \(D=v(F^+)\). By random deletion, \(\operatorname{ex}(t;F)/t\to\infty\), so fix \(T\) with \(\operatorname{ex}(t;F)\ge Dt\) for all \(t\ge T\). In an \(F^+\)-free graph on \(n\) vertices, prune vertices of degree less than \(D\) until \(n-t\) vertices remain. The residue is \(F\)-free by greedy leaf extension, and at most \(Dt\) edges were lost. For \(t\ge T\), connectedness gives \(\operatorname{ex}(n-t;F)+\operatorname{ex}(t;F)\le\operatorname{ex}(n;F)\), by taking a disjoint union of two \(F\)-free graphs. Thus there are at most \(\operatorname{ex}(n;F)\) edges in that case. For \(t<T\) the additive cost is at most \(DT\). \(\square\)

For a separate exact gap, suppose \(F\) is bipartite and every graph obtained by deleting an induced matching from a fixed graph \(J\) still contains \(F\). The empty matching is allowed. Here an induced matching means the subgraph on its endpoints has exactly the matching edges. Then
\[
 \operatorname{ex}(n;J)\ge\operatorname{ex}(n;F)+
 \left\lfloor\frac{n^2}{2(2\operatorname{ex}(n;F)+n)}\right\rfloor.
\]
Take an extremal \(F\)-free graph on \(n\) vertices with \(m\) edges. In a random vertex order, vertices that precede all their neighbors form an independent set with expected size \(\sum_v1/(d(v)+1)\ge n^2/(2m+n)\). Add a matching within such an independent set. Any copy of \(J\) in the enlarged graph uses new edges that come from an induced matching of \(J\): the endpoints of those edges lie in the old independent set and their only new edges to one another are the matching edges. Removing the induced matching from \(J\) would embed \(F\) in the old graph. This contradiction proves the gap. It tends to infinity since \(F\) is bipartite and \(\operatorname{ex}(n;F)=o(n^2)\). \(\square\)

Consequently a connected bipartite cyclic core \(F\) can serve as an exact comparison at an \(l\to l+1\) step even when its upper bound uses pendant vertices: first choose the leaves to give a \((k,l)\)-pattern. The lower bound for each \((k,l+1)\)-pattern follows if it satisfies the induced-matching condition for \(F\) or has an independently known gap tending to infinity over \(\operatorname{ex}(n;F)\).

## Splitting vertices and adding independent vertices to the elliptic cone

Write \(V=\mathbb F_q^4\), let \(Q\) be an elliptic nondegenerate quadratic form, and let \(U_0=\{z\ne0:Q(z)=0\}\). The old graph joins distinct \(x,y\in U_0\) at pairing \(B(x,y)=1\). Here \(N_0=|U_0|=(q^2+1)(q-1)\). Write \(J=K_{4,4}-e\).

**Bounded splitting.** Replace each old vertex \(u\) by a set of at most \(b\) vertices, possibly empty. Between two replacement sets one may use an arbitrary bipartite graph whenever the corresponding old vertices were adjacent. If the result \(G\) on \(N\) vertices avoids \(J\), then
\[
 e(G)\le \tfrac12 N^{5/3}+O_b(q^{9/2}).
\]
In particular there is no gain in leading coefficient when \(N\asymp q^3\).

Apply the bounded-fiber bound above, with \(U_i\) the set of old vertices having at least \(i\) replacements. This bounds the edge count by \(\sum_{i=1}^b e(G_0[U_i])+O_b(q^{9/2})\), where \(G_0\) is the old graph. Its adjacency estimate from the cone modification argument gives
\[
 \sum_i e(G_0[U_i])
 \le \tfrac12(q^2/N_0)\sum_i |U_i|^2+\tfrac q2N .
\]
Set \(s=N/N_0\). Since \(0\le |U_i|/N_0\le1\) and \(\sum_i |U_i|/N_0=s\), the sum of the squared ratios is at most \(\min(s,s^2)\le s^{5/3}\). Also \(q^2N_0=N_0^{5/3}+O(q^4)\). The bound follows since \(N=O_b(q^3)\). \(\square\)

**Independent extension at the original pairing.** Suppose \(q>5\) is odd. Adjoin an independent set \(D\subset V\setminus(U_0\cup\{0\})\), with old-to-new edges exactly at \(B=1\). The graph avoids \(J\) if and only if every affine line avoiding zero and having nonisotropic direction contains at most three points of \(U_0\cup D\). If it avoids \(J\), the set of projective directions represented in \(D\) has size \(O(q^2)\).

First, an affine line avoiding zero meets \(U_0\) in at most two points. Otherwise the restriction of \(Q\) vanishes identically on the line, giving a totally isotropic plane because the line avoids zero. An elliptic form has no such plane. It follows that any three distinct old vertices with a common neighbor are linearly independent: pairing against the common neighbor turns any linear dependence into an affine dependence. Their common neighbors lie on an affine line \(L=x+\mathbb F_q v\) avoiding zero. In particular the old graph avoids \(K_{3,3}\).

In a copy of \(J\), new vertices on opposite sides would have to occupy the single missing cross pair. The remaining six old vertices would give \(K_{3,3}\), so at least one side is entirely old. Its three full vertices force all four vertices of the other side onto a common line \(L\) as above. The old vertices adjacent to two distinct points of \(L\) satisfy \(B(v,y)=0\) and \(B(x,y)=1\). If \(v\) is isotropic, the only isotropic direction in \(v^\perp\) is the direction of \(v\), so at most one old vertex meets both equations. Thus \(L\) has nonisotropic direction.

Conversely a line of nonisotropic direction \(v\) avoiding zero has at least \(q-1\) old common neighbors. To see this, restrict to the nondegenerate three-dimensional space \(v^\perp\) and let \(x_0\ne0\) be the orthogonal projection of \(x\) to this space. If \(x_0\) is nonisotropic, imposing \(B(x_0,y)=1\) reduces \(Q(y)=0\) to a nonzero norm level on the nondegenerate binary complement of \(x_0\). This has either \(q-1\) or \(q+1\) solutions, by the split binary form and the quadratic field norm, respectively. If \(x_0\) is isotropic, take an isotropic partner with pairing one in \(v^\perp\). After fixing the coordinate of this partner at one, each choice in the one-dimensional complement determines a unique coordinate of \(x_0\), giving \(q\) solutions. None of the old common neighbors can be on \(L\), since self-pairing of an old vertex is zero. Thus four selected points on \(L\) give \(K_{4,4}\) and hence \(J\).

Let \(P\) be the set of represented new directions, choose one vector in \(D\) for each of them and let \(m=|P|\). A projective secant of the old quadric has two old directions, which are the coordinate axes in the associated two-dimensional vector space. If two selected representatives in distinct new directions lie on such a secant, their coordinates are both nonzero. Unless their difference is along one of the two old axes, their affine line meets both axes in nonzero points, avoids zero, and has nonisotropic direction. The two old axis points and the two representatives would violate the line bound. So every such pair of representatives has isotropic difference.

For each old direction \(o\), there are \(q^2\) projective secants through \(o\). Each new direction lies in \(q+1\) old tangent planes, since its polar plane cuts the old quadric in a conic. It therefore lies on a secant with exactly \(q^2-q\) choices of old direction. Summing pairs over secants through old directions and using Cauchy on the secant occupancies gives at least
\[
 \frac{m^2(q^2-q)^2}{4q^2(q^2+1)}-\frac{m(q^2-q)}4
\]
unordered representative pairs related by a projective secant. The factor \(1/2\) for counting each secant twice is included here. On the other hand the additive graph on \(V\) with differences in \(\{z:Q(z)=0\}\), including loops, has constant eigenvalue \(|U_0|+1\) and all other eigenvalues of magnitude at most \(q^2\). Indeed insert the additive character formula for the equation \(Q(z)=0\). The zero multiple contributes nothing at nontrivial frequency, and each nonzero multiple is a product of four one-dimensional quadratic Gauss sums of absolute value \(\sqrt q\). Thus the number of unordered pairs of representatives with isotropic difference is at most
\[
 \frac{|U_0|+1}{2q^4}m^2+\frac{q^2}{2}m.
\]
The lower bound on the secant pairs and the upper bound on the isotropic differences imply \(m=O(q^2)\). In particular, if the independent extension has \(o(q)\) vertices per direction uniformly, then it contributes \(o(q^3)\) new vertices. A direction with at least three selected scalars cannot lie on a secant together with any other represented direction, since the two coordinate agreements can accommodate at most two of its scalars. This gives a further restriction on extensions with large scalar fibers. \(\square\)

## Arbitrary independent extensions of sublinear order

Keep the full elliptic cone and adjoin \(t\) independent vertices with arbitrary old neighborhoods. If the result avoids \(K_{4,4}-e\), it has \(O(tq^2+t^{2/3}q^3)\) new edges. In particular an independent extension of size \(o(q^3)\) cannot improve the leading coefficient.

For a pair of old vertices \(a,b\), put \(S=N_A(a)\cap N_A(b)\) and \(d_x(S)=|N(x)\cap S|\) for each new \(x\). If a new vertex has at least four neighbors in \(S\), each triple among them is contained in no other new vertex's neighborhood. Otherwise the original pair, the two new vertices, and those three columns plus a fourth neighbor of the first new vertex give the fifteen-edge pattern. Hence
\[
 \sum_{x:\,d_x(S)\ge4}\binom{d_x(S)}3\le\binom{|S|}3=O(q^3).
\]
Average over old pairs. Each old neighbor of \(x\) contributes at the \(\binom{q^2}{2}\) pairs inside its own old neighborhood, so the average \(d_x(S)\) is \(p d(x)\) with \(p=\binom{q^2}{2}/\binom{|U_0|}{2}=\Theta(q^{-2})\). Jensen gives \(\sum_x (p d(x)-3)_+^3=O(q^3)\). Hölder then gives \(p\sum_xd(x)\le3t+O(t^{2/3}q)\), proving the bound. \(\square\)

## Exact cost of one new vertex on the full elliptic cone

For odd \(q\ge7\), add a vertex \(x\) with an arbitrary old neighborhood \(S\subseteq U_0\) to the full elliptic cone. Keeping \(K_{4,4}-M_2\)-avoidance is possible with \(|S|=q^2-1\), and this is the maximum. Keeping \(K_{4,4}-e\)-avoidance is possible with \(S=U_0\), since deleting any vertex of the fifteen-edge pattern leaves a \(K_{3,3}\).

**Upper bound for the matching deletion.** For an old vertex \(a\), write \(S_a=S\cap N_A(a)\). Index \(N_A(a)\) by \(z\in\mathbb F_{q^2}\), using coordinates with \(a=(1,0,0)\) in which the old vertex with index \(z\) is \((\mathrm N(z),1,z)\). Two such vertices are adjacent exactly when \(\mathrm N(z-z')=1\). A circle means a nonzero norm level about a specified center in this affine plane. Two distinct circles, a circle and a line, or two distinct lines intersect in at most two points. The circle centered at the index of \(b\) with radius squared one is denoted \(C_b\).

Fix any \(b\in S_a\). Use the old point-line incidence coordinates for the pair \(a,b\) from the local maximality proof. The index of \(b\) becomes zero. Every other column with index \(z\) corresponds to the line \(\mathrm{Tr}(u z^q)=\mathrm N(z)\). If three such lines are not projectively concurrent, one meets the other two in distinct finite points. The corresponding two old rows, together with \(a,x\), and the three columns together with \(b\), give the matching deletion, provided all eight vertices are distinct. This distinctness holds when the three selected columns are outside \(N_A(b)\), since both added rows from the intersections belong to \(N_A(b)\setminus\{a\}\).

It follows that the lines of the points indexed by \(S_a\setminus(C_b\cup\{b\})\) are in a pencil. Indeed, any two determine a common projective point, and every other line must pass through it. Concurrency at a finite point \(u\) gives the equation \(\mathrm N(z-u)=\mathrm N(u)\) for the indices \(z\). Concurrency at infinity forces the indices \(z\) to lie on a line through zero. In the original coordinates this shows that \(S_a\subseteq C_b\cup D_b\) with \(D_b\) a circle or line through \(b\).

Suppose \(|S_a|>8\). The pairs \(\{C_b,D_b\}\) are pairwise intersecting as sets of components. Otherwise the intersection of their two unions would contain at most eight points. A family of pairwise intersecting two-element sets has a common element or uses only three elements in total. Here the latter alternative is impossible since the \(C_b\) are all distinct. Thus a common component \(D\) contains every \(b\in S_a\) except possibly one for which \(C_b=D\).

There can be no such exception \(b_0\). If it existed, \(S_a\) would contain \(b_0\) and at least eight points of its unit circle. Choose one of those circle points as the full column \(b_1\), and use the incidence coordinates rooted at \(a,b_1\). The other circle points give a pencil through the row represented by \(b_0\), because \(b_0\) is adjacent to each of their old vertices and to \(b_1\). The line of the column \(b_0\) does not pass through that row. Choose two further circle points outside \(N_A(b_1)\) whose lines are nonparallel to the line of \(b_0\). The adjacency restriction excludes at most two points by the distinct-circle intersection bound, and the parallel restriction excludes at most one line from the pencil. The line of \(b_0\) meets the two selected lines in distinct points. With \(b_0\) as the second full column and \(b_1\) as the first, these intersections give the two required rows of the matching deletion. They cannot coincide with \(b_0\) by adjacency to it, or with the two other columns by their exclusion from \(N_A(b_1)\). This contradiction proves that \(S_a\) lies in one circle or line.

Now \(|S_a|\le q+1\) also when \(|S_a|\le8\). Double counting \(S\)-to-old incidences gives \(q^2|S|\le |U_0|(q+1)=q^4-1\), hence \(|S|\le q^2-1\).

**Attainment.** Take all old vectors whose directions lie in a projective plane cutting the elliptic quadric in a conic. There are \(q+1\) such directions, giving \(|S|=(q+1)(q-1)\). In a matching-deletion copy, \(x\) must be full, since deleting a deficient vertex from \(K_{4,4}-M_2\) leaves \(K_{3,3}\). Let \(a\) be the other full row and \(b\) one full column. Under the incidence coordinates for \(a,b\), the projective plane condition on the column \((\mathrm N(z),1,z)\) is a linear equation in \(\mathrm N(z)\) and the two coordinates of \(z\), with zero constant term because \(b\) has index zero. Thus its indices are on a line or circle through zero and the incidence lines of the three other columns are projectively concurrent. They cannot supply two distinct finite intersections on the line for the remaining full column. This rules out the copy and proves attainment. \(\square\)

## Dense saturated graphs avoiding the adjacent deletion

Let \(J=K_{4,4}-e\) and \(F'=K_{4,4}-S_2\), where \(S_2\) consists of two incident edges. At an unbounded sequence of orders \(N\) there are \(K_{3,4}\)-free, hence \(F'\)-free, graphs with \((1/2+o(1))N^{5/3}\) edges in which adding any nonedge gives \(J\). Thus \(F'\)-avoidance and density at Brown's coefficient do not guarantee a single-edge augmentation.

### Using a saturated graph inside scalar fibers

Use coordinates \((a,b,z_1,z_2)\) with \(Q=ab-z_1^2+D z_2^2\) for a nonsquare \(D\), and the polar form \(B(x,y)=Q(x+y)-Q(x)-Q(y)\). Take an odd prime power \(q\) with \(-3\) a nonzero square. The cone with distinct vertices adjacent at \(B=1\) has \(q^2+1\) scalar fibers of size \(q-1\). Let \(T=-T\subseteq\mathbb F_q^*\) have even size \(s\). Retain the vectors with first coordinate in \(T\) in every direction except the direction of \((0,1,0,0)\); in this last direction retain the vectors \((0,b,0,0)\) with \(b\in T^{-1}\). The retained set \(U\) has size \(N=(q^2+1)s\).

Suppose \(L\) is a \(K_{3,4}\)-free \(J\)-saturated graph on \(s\) vertices with a perfect matching. Place a copy of \(L\) in every retained scalar fiber, mapping the perfect matching to the antipodal pairs. Keep every old edge between retained vertices. The existing scalar-fiber construction proves that the resulting graph avoids \(J\). Its proof applies after restriction of the old cone. The result also avoids \(K_{3,4}\). Indeed, in an occurrence of \(K_{3,4}\) with two same-fiber vertices on one side, both parts are in that fiber, by the at-most-one old neighbor per other fiber. Otherwise its fiber edges form a matching. At least two are needed because the old graph is \(K_{3,3}\)-free. For two matched rows \(x_1,x_2\) with columns \(a_1x_1,a_2x_2\), the old cross pairings imply \(a_1=a_2=a\) and \(B(x_1,x_2)=1/a\). The third row \(x_3\) has pairing \(1/a\) with both \(x_1,x_2\). There is at least one unmatched column \(y\); all its edges to the three rows are old. The four vectors \(x_1,x_2,x_3,y/a\) have equal nonzero pairings, excluded by the same Gram determinant argument as in the scalar-fiber construction.

In-fiber nonedges are saturated by \(L\). We show that cross-fiber nonedges are saturated if \(q\ge307\) and \(d=q-1-s\le q/50\).

### Completing a cross-fiber nonedge

Fix retained \(x,y\) in different directions, with \(\tau=B(x,y)\ne1\). Ellipticity gives \(\tau\ne0\). Choose a retained cone vector \(u\) with \(B(x,u)=-1\), \(B(y,u)=1\), and put \(v=-u\). Then \(uv\) is an in-fiber edge and \(xv,uy\) are old edges. Over the full cone there are \(q+1\) choices of \(u\), since the orthogonal complement of the hyperbolic plane \(\langle x,y\rangle\) is an anisotropic plane, and the two pairing equations give a nonzero norm level there.

For any distinct-direction retained roots, a two-pairing conic at right-hand sides in \(\{1,-1\}\) loses at most \(2d+1\) vertices in passing from the full cone to \(U\). If its two defining normals span a plane containing the infinity direction, one normal is in that direction, since the only two isotropic directions in the plane of the normals are those of the normals. The first coordinate on the conic is then the signed reciprocal of its retained scalar, and is in \(T\). Otherwise imposing any finite first coordinate gives an affine line avoiding zero and hence at most two solutions. The infinity direction contributes at most one omitted vector. This proves the loss estimate, gives a retained choice of \(u\), and shows that the conics
\[
 R=\{a\in U_0:B(y,a)=B(v,a)=1\},\qquad
 C=\{b\in U_0:B(x,b)=B(u,b)=1\}
\]
each lose at most \(2d+1\) vertices. The two conics are disjoint since they prescribe opposite pairings with \(u\), and neither contains any root \(x,y,u,v\).

In the old bipartite graph between \(R\) and \(C\), each vertex has at most two neighbors. For example, imposing adjacency to \(a\in R\) on \(C\) gives a line avoiding zero. The equation cannot hold identically on the affine plane of \(C\): that would require \(a\in\langle x,u\rangle\), whose only old directions are \(x\) and \(u\), neither yielding a member of \(R\). The other side is symmetric. For \(a\in R\), set \(h=-B(a,x)\). The neighbor discriminant (2) in the two-conic argument reduces to \(D_0(h)=h(h-4)\) after dividing by the square of \(B(x,u)\).

The conic equation for \(R\) takes the form \(r^2=\kappa E(h)\), where
\[
 E(h)=(1-h-\tau)^2-4\tau h,\qquad \kappa\ne0.
\]
For a direct calculation, put \(w=y+x+\tau u\). It is perpendicular to \(x,u\) and has \(Q(w)=\tau\). Take a nonzero \(j\) perpendicular to \(\langle x,u,w\rangle\). The two pairing equations for \(R\) give \(a=x+hu+\frac{1-h-\tau}{2\tau}w+rj\), and \(Q(a)=0\) gives \(\kappa=-1/(4\tau Q(j))\). Both \(E,D_0\) have distinct roots, and \(E(0)=(1-\tau)^2\ne0\), so \(ED_0\) is not a square. The quadratic sums of the first two polynomials have magnitude one, and the Weil bound gives magnitude at most \(3\sqrt q\) for the product. Expanding \((1+\chi(\kappa E(h)))(1-\chi(D_0(h)))/4\) and discarding roots of the two polynomials shows that at least \((q-2-3\sqrt q)/4-2\) values of \(h\) give two points in \(R\) with two neighbors each in \(C\). On the other side, at most four vertices of \(C\) have degree one: their discriminant is \(Y(Y+4)\) with \(Y=B(b,y)\), and each value of \(Y\) occurs at most twice on \(C\).

Thus at least \(q-3\sqrt q-14\) old edges \(ab\) with \(a\in R,b\in C\) have both endpoints of degree two. Each gives a path \(c,b,a,f\) by extending at both ends. Each vertex lies on at most four of these paths when they are counted by their middle edges. Since \(q-3\sqrt q-14>4(4d+2)\) under the stated bounds, one path survives the restriction to \(U\). Adding \(xy\) now gives \(J\) with rows \(x,u,a,c\) and columns \(y,v,b,f\); only \(cf\) can be missing. This proves cross-fiber saturation.

### Starting and iterating the construction

Start at \(q=7\) with every scalar fiber the clique on six vertices. The resulting graph has order \(300\), has a perfect matching and avoids \(K_{3,4}\) and \(J\) by the arguments above. To certify the cross-fiber nonedges in this small field, use \(D=3\) in \(Q\) and normalize \(x=(1,0,0,0)\), \(y=(0,\tau,0,0)\) by an isometry of the quadratic space. The following witnesses use \(v=-u\), \(B(x,u)=-1\), \(B(y,u)=1\), and give the indicated old path in \(R,C\).

| \(\tau\) | \(u\) | \(c\) | \(b\) | \(a\) | \(f\) |
| --- | --- | --- | --- | --- | --- |
| 2 | \((4,6,1,2)\) | \((4,5,4,1)\) | \((1,1,2,6)\) | \((4,2,5,1)\) | \((6,1,3,6)\) |
| 3 | \((5,6,0,2)\) | \((5,5,2,0)\) | \((3,1,3,4)\) | \((5,1,2,4)\) | \((4,1,2,0)\) |
| 4 | \((2,6,1,1)\) | \((2,5,3,3)\) | \((2,1,3,0)\) | \((2,1,4,0)\) | \((3,1,4,4)\) |
| 5 | \((3,6,0,1)\) | \((3,3,3,0)\) | \((1,1,2,1)\) | \((3,5,2,6)\) | \((2,1,3,0)\) |
| 6 | \((6,6,0,3)\) | \((6,3,3,2)\) | \((6,1,2,2)\) | \((6,1,2,5)\) | \((4,1,3,5)\) |

Use \(q=307\) at \(s=300\), obtaining order \(28\,275\,000\). At that order use \(q=28\,275\,031\). These primes are \(1\bmod 3\), are above the input orders, and satisfy \(d\le q/50\). After these steps the new order exceeds \(8\cdot10^9\). From then on, for every input order \(s\) there is a prime \(s<q\le1.01s\) with \(q\equiv1\bmod3\), by the explicit estimate for \(\theta(x;3,1)\) of [Bennett, Martin, O'Bryant and Rechnitzer](https://arxiv.org/abs/1802.00085). The smallest eligible prime has \(q/s\to1\) by the prime number theorem in this progression. For primes \(q\equiv1\bmod3\) the discriminant \(-3\) is square because the field has nontrivial cube roots of unity. At each step the graph retains a perfect matching from the copies of the input graph, so the construction continues.

Finally \(s/q\to1\), and the retained old graph has \((1/2+o(1))N^{5/3}\) edges by the cone adjacency estimate. The in-fiber edges number at most \(O(q^4)\). This proves the claimed dense saturated examples. \(\square\)

## Fifteen-edge copies in Quintero's full two-system matrix

The [two-system matrix of Quintero](https://github.com/king-tero/separating-k33-k44-turan/blob/main/PROOF.md) contains a \(4\times4\) submatrix with fifteen ones for every sufficiently large field order \(q\). This submatrix uses two trace columns and two norm columns. In the doubled graph these give an actual \(K_{4,4}-e\), with the two norm columns belonging to the extra vertex set. The construction's \(K_{4,4}\)-free lower bound therefore does not carry over to \(K_{4,4}-e\) by keeping all the norm columns.

Use the cited coordinate model over \(k=\mathbb F_q\), \(q\) even. Let \(\delta\in k\) have absolute trace one, write \(\theta^2=\theta+\delta\) in the quadratic extension, and let \(n(a,b)=a^2+ab+\delta b^2\). Old labels are the nonzero zeros of \(Q(a,b,c,d)=n(a,d)+b(c+d)\). The trace relation is \(B(X,Y)=1\), for the polar form of \(Q\). The norm relation is \(n(H(X,Y),B(X,Y))=1\), where \(H(X,Y)=ac'+ca'+\delta(bd'+db')\).

Take the trace columns \(Y_0=(0,\delta,0,1)\) and \(Y_1=(1,\delta,0,1)\). Their old common rows include
\[
 R(t)=\frac{(t,1,t^2,0)}{f(t)},\qquad f(t)=1+t+\delta t^2,\qquad
 R(\infty)=(0,0,\delta^{-1},0).
\]
Here \(f(t)\ne0\) by anisotropy of \(n\). Substitution shows that the rows are on the cone and both polar pairings are one. The row parameters are distinct and the row labels have fourth coordinate zero, unlike either trace column.

For a norm column \(Z=(a,b,c,d)\) put \(g_1=c+d\theta,\ g_2=a+b\theta\), and let \(\lambda=u+v\theta=g_2/g_1\). We take \(n(c,d)=1/\delta\) and \(n(u,v)=\delta^3\). Every such \(\lambda\) can be realized by an old label \(Z\). In fact \(a=uc+\delta vd,\ b=vc+(u+v)d\) gives
\[
 Q(Z)=(u^2+v)c^2+(\delta^2v^2+\delta v+\delta+u+v)d^2 .
\]
There is a nonzero solution \((c,d)\) since this is the square of a linear equation over \(k\). Rescale it to norm \(1/\delta\), using the bijective squaring map. This gives \(g_2=\lambda g_1\) and a nonzero null label.

Now \(R(0)\) and \(R(\infty)\) are adjacent to all norm columns so obtained. For finite \(t\ne0\), the norm test at \(R(t)\) reduces to
\[
 v t^2+(u+\delta+1)t+1=0.
\tag{N.1}
\]
Indeed the numerator of \(H(R(t),Z)+\theta B(R(t),Z)\) is \(g_2t^2+g_1(t+\theta)\). Its norm equals \(f(t)^2\) precisely when the norm of \(\lambda t^2+t+\theta\) equals \(\delta f(t)^2\). Subtracting the right side and dividing by \(t\) gives (N.1).

For a common nonzero root \(t\) of two columns with distinct \(\lambda\), set \(c_t=\delta+1+1/t\). Then \(u=tv+c_t\), and \(n(u,v)=\delta^3\) becomes
\[
 (t^2+t+\delta)v^2+c_tv+c_t^2+\delta^3=0.
\]
When \(c_t\ne0\) this has two distinct solutions exactly when
\[
 \operatorname{Tr}_{k/\mathbb F_2}\!\left(\frac{\delta^3(t^2+t+\delta)}{c_t^2}\right)=1,
\tag{N.2}
\]
using \(\operatorname{Tr}(t^2+t+\delta)=1\). If \(\delta=1\), the left side is the absolute trace of \(t^3\). Since \(q\) is then an odd power of two, cubing permutes \(k^*\), and (N.2) has \(q/2\) solutions.

Otherwise put \(g=(\delta+1)t+1\). The excluded values \(t=0,c_t=0\) correspond to \(g=1,0\), respectively. Expanding the rational function in (N.2), its coefficients at \(g^{-1}\) and \(g^{-2}\) are \(\delta^3/(\delta+1)^3\) and \(\delta^6/(\delta+1)^4\). Inside the trace, the \(g^{\pm2}\) terms can be replaced by their square-root coefficients times \(g^{\pm1}\). Thus the trace is that of a constant plus \(A g+B/g\) for some \(A\), with \(B=\delta^4/(\delta+1)^3\ne0\). The additive Weil bound for Kloosterman sums gives \(q/2+O(\sqrt q)\) choices for (N.2), with the case \(A=0\) following from the sum of a nontrivial additive character over \(k^*\).

On the norm circle \(n(u,v)=\delta^3\), there is at most one label with \(v=0\), and at most two with \(u+\delta+1=0\). Exclude their at most six nonzero roots from consideration. For a remaining \(t\) satisfying (N.2), its two distinct labels \(\lambda,\lambda'\) give two quadratics (N.1) with nonzero leading coefficients, nonzero derivative and constant term one. Both have a second finite nonzero root, and the second roots differ since the common root and constant coefficient would determine the entire quadratic if both roots agreed. Choose the second root \(t'\) of the first polynomial. The rows \(R(0),R(\infty),R(t),R(t')\) and columns \(Y_0,Y_1,Z_\lambda,Z_{\lambda'}\) give the fifteen-edge pattern, with only the last pairing missing. \(\square\)

### Restricting the norm columns

Keep all the trace labels and any set \(\mathcal D\) of norm labels in Quintero's construction. If the resulting graph avoids \(K_{4,4}-e\), then \(|\mathcal D|=O(q^{11/4})\). In particular a restriction of this form cannot retain the positive gain in the leading coefficient.

Fix the old row \(E=(0,1,0,0)\). For any norm column \(Z=(a,b,c,d)\) adjacent to \(E\) we have \(n(c,d)=1/\delta\). Again write \(\lambda=(a+b\theta)/(c+d\theta)=u+v\theta\). The formula for \(Q(Z)\) above is the square of a nontrivial linear form in \(c,d\): otherwise the cone would contain the full two-dimensional \(k\)-space with \(a+b\theta=\lambda(c+d\theta)\), contradicting ellipticity. Thus there is exactly one such column for each \(\lambda\), using the norm condition to fix the scalar. Apart from \(\lambda=0\), the labels split into \(q-1\) norm circles \(n(u,v)=\kappa\) of size \(q+1\).

Fix one circle and choose \(b_0\ne0\) with \(\kappa=\delta b_0^2\). A second common row for the entire circle is \((0,0,b_0^{-1},0)\). More generally take trace columns \((A,b_0,1+d,d)\) and \((A+d,b_0,1+d,d)\), with \(d\ne0\) and \(n(A,d)=b_0\). They have old common rows
\[
 R_d(t)=\frac{(t,1,t^2,0)}{1+dt+b_0t^2},\qquad R_d(\infty)=(0,0,b_0^{-1},0).
\]
The denominator has no zero since \(n(A,d)=b_0\) implies \(\operatorname{Tr}_{k/\mathbb F_2}(b_0/d^2)=1\). Substituting as before shows that a column \(\lambda=u+v\theta\) of the circle is adjacent to \(R_d(t)\) for \(t\ne0,\infty\) exactly when
\[
 v t^2+(u+1+\delta d^2)t+1=0.
\tag{N.3}
\]

For a pair of distinct labels \(\lambda=u+v\theta,\lambda'=u'+v'\theta\) with \(v\ne v'\), set \(t=(u+u')/(v+v')\). If \(t\ne0\), the two equations (N.3) have this common root upon choosing \(\delta d^2=u+vt+1+1/t\). The trace columns exist precisely when
\[
 \operatorname{Tr}_{k/\mathbb F_2}
 \frac{\delta b_0 t}{v t^2+(u+1)t+1}=1 ,
\tag{N.4}
\]
with a nonzero denominator. Exclude the at most three labels with \(v=0\) or \(u=1\), and exclude pairs for which \(t\) is zero or infinite or \(vt^2=1\) or \(v't^2=1\). For all remaining pairs satisfying (N.4), both polynomials have a distinct second root and their second roots are different. As above these pairs give \(K_{4,4}-e\), using \(E\), \(R_d(\infty)\), \(R_d(t)\) and one row at a second root. So the chosen norm columns form an independent set in the graph of these pairs.

We show that this graph on the circle has degrees \(q/2+O(\sqrt q)\) and codegrees \(q/4+O(\sqrt q)\) for all but \(O(1)\) other labels at each fixed label. For a fixed \(\lambda\), its partner is parametrized by
\[
 z=\lambda'=\frac{\kappa}{\lambda}\frac{t+\theta}{t+\overline\theta},
\]
since \(t=(u+u')/(v+v')\) implies \(\lambda\lambda'=\kappa (t+\theta)/(t+\overline\theta)\). This parametrizes the full circle by \(\mathbb P^1(k)\). The exclusions affect only \(O(1)\) partners. In particular \(v't^2=1\) is a polynomial condition of degree at most four after clearing the denominator \(t^2+t+\delta\), and is nonidentically zero by evaluating at \(t=0\). Condition (N.4) is an additive character test on a rational function with two simple poles, because \(v\ne0\) and \(u\ne1\). The Weil bound gives the stated degree.

For the codegrees, compare the two rational functions of the same partner coordinate \(z\). Their sum has a simple pole unless their pole sets coincide. There are only \(O(1)\) labels \(\lambda\) that can have a pole at any given geometric point \(z\) on the projective circle. To check this for \(z\ne0,\infty\), use \(\lambda\) itself as a geometric coordinate with conjugate expression \(\kappa/\lambda\), and put \(c=z/\kappa\). In the pole equation \(vt^2+(u+1)t+1=0\) substitute
\[
 t=\frac{\theta+\overline\theta c\lambda}{1+c\lambda},
 \qquad v=\lambda+\kappa/\lambda,\qquad
 u=\overline\theta\lambda+\theta\kappa/\lambda .
\]
After clearing denominators and cancelling the nonzero factor \(\lambda\), the equation is
\[
 (\overline\theta+\theta\kappa c)
 +(\theta+c+\kappa\overline\theta c^2)\lambda
 +(\overline\theta c+\theta c^2)\lambda^2=0 .
\]
The polynomial is nonzero. Its constant and leading coefficients can both vanish only when \(c=\overline\theta/\theta\) and \(\kappa=1\), and then its middle coefficient, multiplied by \(\theta^2\), is one. At \(z=0,\infty\), the parameter \(t\) is \(\theta\) or \(\overline\theta\), and a pole there requires \(v=1/\delta,\ u=1+1/\delta\), at most one label. This proves the claimed pole bound. Expanding the two trace indicators and applying Weil to the sum of the rational functions gives the codegree estimate, with boundedly many exceptions per row.

Let \(M_c\) be the adjacency matrix of this graph on the circle and \(J_c\) the all-ones matrix of the same size. The absolute row sums of \((M_c-J_c/2)^2\) are \(O(q^{3/2})\) by the degree and codegree estimates, with diagonal and exceptional entries \(O(q)\). Hence \(\|M_c-J_c/2\|=O(q^{3/4})\). Its independent sets have size \(O(q^{3/4})\), by testing on the indicator of an independent set. Including the bounded label exclusions and summing over the circles gives \(|\mathcal D\cap N_N(E)|=O(q^{7/4})\).

Finally the two-system incidence matrix has a transitive row action that preserves the column types. In quadratic-extension coordinates \(\alpha=a+b\theta,\ \beta=c+d\theta\), the cone equation is
\[
 Q(X)=\operatorname{Tr}_{K/k}
       \left(\overline\theta^{\,2}\alpha^2+\alpha\beta+\delta\beta^2\right)=0
 \qquad(K=k(\theta)).
\]
The binary form inside the trace is anisotropic over \(K\), since the absolute trace of \(\delta\overline\theta^{\,2}\) is one. Identify the two coordinates with a quadratic field extension \(L/K\) under which that form is a nonzero multiple of \(\mathrm N_{L/K}\). Multiplication of row vectors by any \(h\in L^*\) with \(c_h=\mathrm N_{L/K}(h)\in k^*\) preserves the cone and acts transitively on its nonzero labels. On each column type multiply instead by \(h/c_h\). The determinant over \(K\) between a row and a column is then unchanged, since multiplication by \(h\) has determinant \(c_h\). Both the trace and the norm tests are therefore unchanged. The certificates used here require all trace-to-row incidences; this ensures distinct original vertices even after the row and trace-column relabelings, since a row cannot be trace-adjacent to itself.

It follows that \(|\mathcal D\cap N_N(X)|=O(q^{7/4})\) uniformly for every old row \(X\). Count these incidences over all \(M=(q^2+1)(q-1)\) rows. Every selected norm column has degree \(q^2\), so \(|\mathcal D|q^2=O(Mq^{7/4})\), as claimed. \(\square\)

### A bound allowing edge deletions

In the same construction, with at least \(\epsilon M\) norm labels retained for a fixed \(\epsilon>0\), avoiding \(K_{4,4}-e\) requires deleting \(\Omega_\epsilon(q^5)\) old or cross edges. In particular the coefficient \(0.5170643\ldots\) of the two-system construction cannot be approached by retaining any subset of its norm labels and deleting edges, with at most a matching inside the extra layer.

For each old root \(X\), relabel to \(E\) using the transitive row action above. If \(m_{X,b_0}\) is the number of selected norm neighbors in the circle indexed by \(b_0\), the bad-pair graph supplies
\[
 \frac14 m_{X,b_0}^2-O(q^{3/4}m_{X,b_0})
\]
unordered pairs giving the stated certificates. The sum of the \(m_{X,b_0}\) over all roots and circles is \(|\mathcal D|q^2-O(M)\), as only one label per neighborhood belongs to \(\lambda=0\). Cauchy across at most \(Mq\) groups gives \(\Omega_\epsilon(q^6)\) certificates after the \(O(q^{3/4}|\mathcal D|q^2)=o(q^6)\) error. Count them with their old root \(X\) and their unordered pair of norm columns, choosing a second root of just one of the two polynomials (N.3) for each pair.

Every edge belongs to only \(O(q)\) of these certificates. To see this, write \(\overline r\) for the conjugate over \(K\) in the multiplication model \(L\) above. Under the simultaneous row and column relabeling, the value \(\omega=\overline r\,y\) of a row-to-column edge is invariant, since the row is multiplied by \(h\) and the column by \(h/\mathrm N_{L/K}(h)\). For any fixed \(\omega\) and column label \(y\), the row label is determined by \(r=\overline\omega\,y/\mathrm N_{L/K}(y)\). The actual row and its normalized label determine the multiplier uniquely.

First consider a trace edge. If its row is the root \(E\) in the normalized certificate, the given actual edge fixes the multiplier and the trace column. The trace column fixes \(b_0,d\) and the unordered pair of trace columns. There are \(O(q)\) choices of the common root \(t\); for each, the two norm columns are determined by the norm circle and the linear equation (N.3). If the edge's normalized row is \(R_d(\infty)\), its direction is fixed. A fixed \(\omega\) then fixes the direction of the trace column, and the trace test with \(E\) fixes its scalar. This again leaves \(O(q)\) choices. If the edge's normalized row is one of the other two finite rows, its last coordinate is zero. The invariant equation imposes a nontrivial homogeneous linear constraint on \(y\), since multiplication by \(\overline\omega\) is invertible and \(\mathrm N_{L/K}(y)\in k^*\). Together with \(B(E,y)=1\), this leaves an affine plane avoiding zero, or no solutions. The plane has at most \(2q\) null labels, by the line bound for the elliptic cone. For each possible \(y\), the row and its parameter are fixed. If it is the common root \(t\), the unordered pair of norm columns is determined. If it is the other root \(t'\), at most two norm labels in the circle satisfy (N.3) at \(t'\). Each determines the common root as its other root and then determines the other label. This proves the bound for trace edges.

For a norm edge at the root \(E\), the normalized column is fixed and has at most \(q\) partners in its circle. For a norm edge at \(R_d(\infty)\), the invariant fixes the direction of the column and the norm test with \(E\) fixes its scalar, so the same bound holds. At a finite row other than \(E\), the invariant gives a nontrivial homogeneous linear equation on the normalized norm column \(Z=(a,b,c,d)\) in addition to \(n(c,d)=1/\delta\) and \(Q(Z)=0\). This gives \(O(q)\) possibilities. If the linear equation has a nonzero coefficient at \(b\), eliminate \(b\) in \(Q\), leaving a quadratic in \(a\) for each of the \(q+1\) pairs \(c,d\). If its coefficient at \(b\) is zero but that at \(a\) is nonzero, it fixes \(a\) and \(Q\) fixes \(b\) unless \(c=d\), an exception for at most one \(c,d\). Otherwise the equation cuts the norm conic of \(c,d\) in at most two points, each leaving at most \(2q\) choices of \(a,b\). For each resulting column the row and its parameter are fixed. That parameter and (N.3) determine \(d\) in the trace columns, and then the common root and other norm column are determined up to the two possible roles of the finite row. This proves the claimed edge bound.

To avoid the fifteen-edge pattern, every certificate counted must lose an edge. The two estimates give the deletion lower bound. The normalized edge count before deleting edges is asymptotic to \((1/2+\alpha)/(1+\alpha)^{5/3}\) when \(|\mathcal D|/M\to\alpha\). It has a unique maximum at \(\alpha=1/4\), so near its maximum the deletion lower bound applies with \(\epsilon\) bounded away from zero. This gives a fixed strict loss from that maximum. \(\square\)

## Exact equalities from attaching a sparser graph

For fixed graphs \(F,B\), if
\[
 \operatorname{ex}(n;F)>\operatorname{ex}(n;B)+v(F)n,
\]
then \(\operatorname{ex}(n;F\sqcup B)=\operatorname{ex}(n;F)\). Indeed, an \((F\sqcup B)\)-free graph containing \(F\) becomes \(B\)-free after deleting the vertices of a copy of \(F\). The lost edges number at most \(v(F)n\). A graph avoiding \(F\) attains the reverse inequality. Thus, for example, any \(F\) with \(\operatorname{ex}(n;F)=\omega(n^{3/2})\) has exactly the same extremal number as \(F\sqcup P_4\) and \(F\sqcup C_4\) at every sufficiently large order.

There is a connected variant at infinitely many orders. Fix a vertex of \(F\) and form \(F^{\square}\) by identifying it with one vertex of a new four-cycle. If \(\operatorname{ex}(n;F)=\omega(n^{3/2})\), then
\[
 \operatorname{ex}(n;F^{\square})=\operatorname{ex}(n;F)
\]
at every sufficiently large strict record of \(\operatorname{ex}(n;F)-C n^{3/2}\), where \(C=v(F)+5\). These records are unbounded. To prove this, in an \(F^{\square}\)-free graph on \(n\) vertices, prune vertices of degree below \(\sqrt n+v(F)+3\). The residue is \(F\)-free: given a copy of \(F\), remove its vertices other than the designated root \(v\). The remaining minimum degree is at least \(\sqrt n+4\). If there were no four-cycle through \(v\), the sets \(N(u)\setminus\{v\}\) for \(u\in N(v)\) would be pairwise disjoint, but their total size would exceed \(n\). If \(t>0\) vertices were pruned, the strict record condition gives
\[
 \operatorname{ex}(n;F)-\operatorname{ex}(n-t;F)
 >C(n^{3/2}-(n-t)^{3/2})\ge Ct\sqrt n .
\]
This exceeds the cost of pruning. If \(t=0\), the host itself avoids \(F\). Both cases give the desired upper bound, and \(F\subseteq F^{\square}\) gives the lower bound.

In particular, if \(F\sqcup P_4\) attains \(f(n;v(F)+4,e(F)+3)\) at arbitrarily large orders under the growth hypothesis, then the next step fails at those orders. For the connected variant, a pendant path with three new vertices takes the place of \(P_4\), and the equality criterion applies if the resulting pattern minimizes at unboundedly many of the indicated records. These criteria require proving the minimizing property against all patterns at the corresponding parameters.

## An upper coefficient for repeated witnesses on partite hypergraphs

Let \(r\ge3\) and let \(\mathcal B\) be a fixed simple \(r\)-uniform \(r\)-partite hypergraph with at least one edge. Form \(F\) from \(I(\mathcal B)\) by giving each hyperedge \(t\ge2\) separate witnesses. Then
\[
 \operatorname{ex}(n;F)\le
 \left(\frac{\max\{t-r+1,0\}^{1/r}}2+o(1)\right)n^{2-1/r}.
\]
In particular, for \(r=t=3\) the leading coefficient is exactly \(1/2\), since \(F\) contains \(K_{3,3}\).

Let \(S_P\) be the common neighborhood of \(P\) in an \(F\)-free graph \(G\), and put \(c(P)=|S_P|\) for every vertex set \(P\). Fix \(K>t e(\mathcal B)+v(\mathcal B)\). The \(r\)-graph \(\mathcal R_K\) of \(r\)-sets with \(c(A)\ge K\) is \(\mathcal B\)-free by greedy witness selection. A fixed positive proportion of the \(r\)-sets of every \(S_P\) of size at least \(h=v(\mathcal B)\) are missing from \(\mathcal R_K\), by counting \(h\)-sets. For \(|P|=r-1\), the missing \(r\)-sets contribute at most \(\binom{K-1}{r-1}\binom nr\) incidences summed over \(P\). Consequently
\[
 \sum_{|P|=r-1}\binom{|S_P|}{r}=O(n^r),\qquad
 \sum_{|A|=r}\binom{c(A)}{r-1}=O(n^r),\qquad
 \sum_v d(v)^r=O(n^r).
\]
The first estimate includes an additive \(O(n^{r-1})\) from small neighborhoods. The second is double counting. The third follows from \(\sum_v\binom{d(v)}r=\sum_{|A|=r}c(A)\) and \(j=O_r(1+\binom{j}{r-1})\) for nonnegative integers \(j\).

Trim degrees above \(C n^{1-1/r}\) for a large fixed \(C\), losing \(O(C^{1-r}n^{2-1/r})\) edges. In the trimmed graph the \(r\)-graph \(\mathcal R_t\) of sets with \(c(A)\ge t\) has \(o(n^r)\) edges. If it were dense along a subsequence, partite hypergraph supersaturation gives \(\Omega(n^h)\) embeddings of \(\mathcal B\) in it. An embedding extends to \(F\) whenever its hyperedges have pairwise disjoint witness pools that avoid all branch vertices. A branch vertex serving as a witness accounts for \(O(n^{h-r-1}\sum_v d(v)^r)=O(n^{h-1})\) embeddings. A witness common to two distinct hyperedges accounts for at most \(O(n^{h-r-1}\sum_v d(v)^{r+1})=o(n^h)\), by the degree cap. If \(h=r\), there is only one hyperedge and neither collision is possible. Thus a positive density of \(\mathcal R_t\) would give \(F\).

The sets \(A\) with \(t\le c(A)<K\) now contribute \(o(n^r)\) to the \((r-1)\)-st binomial moment. For the sets of codegree at least \(K\), use the partite hypergraph Turán theorem inside each \(S_P\) with \(|P|=r-1\) to get \(e(\mathcal R_K[S_P])=o(|S_P|^r)\) as \(|S_P|\to\infty\), uniformly over the neighborhoods. For each small fixed tolerance, the bounded-size neighborhoods contribute only \(O(n^{r-1})=o(n^r)\). The others contribute at most the tolerance times \(\sum_{|P|=r-1}|S_P|^r=O(n^r)\). Double counting again gives
\[
 \sum_{\substack{|A|=r\\c(A)\ge t}}\binom{c(A)}{r-1}=o(n^r).
\]

Finally put \(s=r-2\) and \(\tau=\max\{t-r+1,0\}\). For each \(s\)-set \(P\) put \(b_P=\sum_{v\notin P} c(P\cup\{v\})\), and put \(E_P=\sum_{A\in\binom{S_P}{r},\ c(A)\ge t}(c(A)-s)\). The preceding moment estimate gives \(\sum_{|P|=s}E_P=(s+1)\sum_{|A|=r,\ c(A)\ge t}\binom{c(A)}{s+1}=o(n^r)\). Counting witnesses outside the fixed roots gives
\[
 \sum_{v\notin P}\binom{c(P\cup\{v\})}{r}
 =\sum_{A\in\binom{S_P}{r}}(c(A)-s)
 \le\tau\binom{c(P)}r+E_P .
\]
Using \(r!\binom jr\ge(j-r+1)_+^r\), Jensen's inequality, and the subadditivity of \(x^{1/r}\), we obtain
\[
 b_P\le (r-1)n+\tau^{1/r} n^{1-1/r}c(P)
       +n^{1-1/r}(r!E_P)^{1/r}.
\]
Sum over \(P\) and apply Hölder to the \(E_P\) terms. The error is \(o(n^{r-1+1/r})\). Also \(\sum_P b_P=\sum_u(d(u)-s)\binom{d(u)}s\) and \(\sum_P c(P)=\sum_u\binom{d(u)}s\). Since the sequences \(d(u)\) and \(\binom{d(u)}s\) have the same order, the former sum is at least \((2e(G)/n-s)\sum_P c(P)\). If \(e(G)=\Omega(n^{2-1/r})\) along a subsequence then Jensen gives \(\sum_Pc(P)=\Omega(n^{r-2+2/r})\). Dividing by this sum gives \(2e(G)/n\le(\tau^{1/r}+o(1))n^{1-1/r}\). Orders with \(e(G)=o(n^{2-1/r})\) already satisfy the claim. Let \(C\) grow after the asymptotic estimate to recover the untrimmed bound. \(\square\)

## Rectangular restrictions of the four-dimensional bilinear construction

Let \(B\) be a nondegenerate symmetric bilinear form on \(\mathbb F_q^4\). Use two disjoint graph parts labelled by arbitrary sets \(U,V\subseteq\mathbb F_q^4\setminus\{0\}\), and put an edge across the parts exactly when \(B(u,v)=1\). The two label sets may overlap. Put \(N=|U|+|V|\), and assume \(N=\Theta(q^3)\). If the graph is \(K_{4,4}-e\)-free, then
\[
 e(G)\le (2^{-4/3}+o(1))N^{5/3} < (0.397+o(1))N^{5/3}.
\]
Thus the rectangular construction at this scale cannot improve the coefficient \(1/2\) used in the eight-vertex comparison. This extends the construction audit to independent choices of the two label sets. It gives no unrestricted upper bound on \(\operatorname{ex}(N,K_{4,4}-e)\).

**Proof.** Pass to any subsequence on which \(|U|/q^3\to a\) and \(|V|/q^3\to b\). The ambient matrix estimate in *Arbitrary vertex restrictions in the four-dimensional bilinear construction* applies to two different indicator vectors, including labels appearing on both sides. It gives
\[
 e(G)=|U||V|/q+O\bigl(q^{3/2}\sqrt{|U||V|}+|U||V|/q^5\bigr).
\]
In particular the normalized edge count tends to \(ab/(a+b)^{5/3}\).

Suppose first that \(a,b>1\). We show there are \(O_{a,b}(q^8)\) copies of \(K_{3,3}\). As in the symmetric model each copy has a collinear side. Consider lines \(L\) on the \(U\) side, with \(h_L=|U\cap L|\) and \(s_L=|V\cap L^*|\). The line of a collinear triple with a common neighbor avoids zero. Its dual plane \(L^*\) consists of labels pairing to one with every point of \(L\). The contribution of \(L\) to our count is \(\binom{h_L}{3}\binom{s_L}{3}\).

Choose \(0<\eta<(b-1)/2\). The number of affine planes meeting \(V\) in at most \((1+\eta)q\) points is \(O_b(q^5)\). A uniform affine plane has mean \(|V|/q^2\), pairwise nonpositive inclusion covariance and variance at most the mean. Chebyshev's inequality and the \(O(q^6)\) total number of planes give the count. Duality is injective, so there are only \(O_b(q^5)\) lines with \(s_L\le (1+\eta)q\). If \(s_L\ge4\), then \(h_L\le3\) by \(K_{4,4}\)-avoidance. If \(s_L\le3\), use \(h_L\le q\). Each such line contributes \(O_b(q^3)\).

Now consider \(L\) with \(h_L\ge3\) and \(s_L>(1+\eta)q\). We have \(h_L=3\) for large \(q\). For any affine line \(M\subseteq L^*\) with \(h'_M=|V\cap M|\ge3\), write \(s'_M=|U\cap M^*|\). The line \(M\) avoids zero because \(L^*\) does. If \(s'_M\ge4\), the complete \(3\times3\) block between the selected triples on \(L,M\) extends by choosing a fourth vertex on each side from the two dual planes. Only the last cross edge is unspecified, giving \(K_{4,4}-e\). Consequently \(s'_M\le3\). The lines \(M\subset L^*\) with \(h'_M\ge3\) have total weight
\[
 \sum_{M:\,h'_M\ge3}h'_M(h'_M-2)
 \ \ge\ s_L(s_L-1)-s_L(q+1)
 \ \ge\ c_b s_L^2
\]
for a constant \(c_b>0\) and large \(q\). The first inequality counts ordered pairs and incidences on all lines of that affine plane and discards the nonpositive terms. Each \(M\) charged in this way lies on the dual of at most one counted \(L\). Indeed \(L\subseteq M^*\) by symmetry, and the three selected points on \(L\) are then all the points of \(U\cap M^*\), so identify the line. Over all affine lines on the \(V\) side the total positive weight is at most \(|V|(|V|-1)\), as a pair determines its line. It follows that \(\sum_L s_L^2=O_b(q^6)\) over these large contributors. Since \(s_L\le q^2\), their total triple-pair count is \(O_b(q^8)\). Interchanging \(U,V\) gives the same estimate on the other possible collinear side, proving the copy bound.

Counting from triples in \(V\), the average number of common neighbors in \(U\) is
\[
 \frac{\sum_{u\in U}\binom{d(u)}{3}}{\binom{|V|}{3}}
 \ \ge\ a-o(1)
\]
by degree convexity and the edge estimate. If \(a>2\), the inequality \(\binom{c}{3}\ge c-2\) for integer \(c\ge0\) gives \(\Omega_{a,b}(q^9)\) copies of \(K_{3,3}\), a contradiction. Likewise \(b\le2\). In this regime \(ab/(a+b)^{5/3}\le (a+b)^{1/3}/4\le 2^{-4/3}\).

Finally, if \(a\le1\) and \(a>0\), write \(r=b/a\). The normalized edge count is \(a^{1/3}r/(1+r)^{5/3}\), bounded by \((3/2)/(5/2)^{5/3}<2^{-4/3}\) by maximizing in \(r\ge0\). The argument is symmetric if \(b\le1\); when either limit is zero the normalized edge count tends to zero. The subsequence argument covers all permissible sequences. \(\square\)

## Six-cycle and three-path bounds for the ten-vertex theta candidate

Let \(T=\Theta(1,5,5)\), the union of two six-cycles sharing precisely an edge and its endpoints. It has ten vertices and eleven edges. In a \(T\)-free graph with maximum degree \(\Delta\), \(m\) edges, and pair codegrees at most a fixed \(t\ge1\), the following bounds hold, where \(C_i\) denotes the number of \(i\)-cycles:
\[
 C_6=O_t(m\Delta),\qquad
 \frac{4m^3}{n^2}\le\binom n2+O_t\bigl(\Delta(m+C_4)\bigr).
\]
In particular
\[
 \operatorname{ex}(n,\{K_{2,t+1},T\})\le (1/2+o(1))n^{4/3}.
\]
The extra forbidden graph \(K_{2,t+1}\) is exactly a fixed bound on pair codegrees. The unrestricted coefficient for \(\operatorname{ex}(n,T)\) remains unresolved here. The general [theta theorem of Liu and Yang](https://epubs.siam.org/doi/10.1137/21M1408439) gives the exponent \(4/3\) but does not give this coefficient.

**Four-edge paths extending a fixed two-edge path.** Fix a two-edge path \(a-u-v\). Only count four-edge paths \(a-x-y-b-v\) whose interior excludes \(u\), so each closes the original path to a six-cycle. Put \(X=N(a)\setminus\{u,v\}\), \(Y=N(v)\setminus\{u,a\}\). Discard paths in which \(x\) or \(b\) lies in \(X\cap Y\), which has size at most \(t\). For any such \(x\) there are at most \(\Delta\) choices of \(b\) and at most \(t\) choices of \(y\) for each pair, and the same argument holds for fixed \(b\). Discard paths with \(y\in X\cup Y\) as well. For each \(x\), there are at most \(t\) choices \(y\in X\cap N(x)\) and, for each such \(y\), at most \(t\) choices \(b\in Y\cap N(y)\). Count the case \(y\in Y\) starting from \(b\). The total discarded is \(O_t(\Delta)\).

Represent the remaining paths by an auxiliary bipartite graph whose edges \(xb\), between \(X\setminus Y\) and \(Y\setminus X\), are labelled by the admissible middle vertices \(y\) of the paths. Every edge has at most \(t\) labels. For a fixed \(x\) and fixed label, at most \(t\) neighbors \(b\) use that label. The same holds for a fixed \(b\). If some edge \(x_1b_1\) has two endpoints of degree at least \(2t+3\), choose other edges \(x_1b_2\) and \(x_2b_1\) with labels \(y_{11},y_{12},y_{21}\) on the three edges all distinct. To do this, fix \(y_{11}\), avoid its occurrences at \(x_1\), then avoid both earlier labels at \(b_1\). The hexagon \(v,b_1,y_{11},x_1,y_{12},b_2,v\) and the hexagon \(v,b_1,y_{21},x_2,a,u,v\) meet precisely in \(vb_1\) and its endpoints, giving \(T\). The disjoint type sets and the discarded paths ensure all other vertices are distinct. Thus each auxiliary edge has an endpoint of degree at most \(2t+2\), and there are \(O_t(\Delta)\) paths including the discarded ones.

**Six-cycle count.** At each edge \(uv\) on a hexagon choose one alternative length-five path. Every other alternative length-five path must pass through one of the first path's four internal vertices. Otherwise the two paths together with \(uv\) give \(T\). With a specified internal vertex at the first or last position, use the two-edge-path bound just proved. At the second or third position, split into a two-edge path with fixed endpoints and a three-edge path with fixed endpoints. The former has at most \(t\) choices, and the latter has at most \(t\Delta\), by first specifying its initial edge and then using the codegree bound. This gives \(O_t(\Delta)\) hexagons per edge.

**Three-path count.** The number of directed length-three walks is \(2\sum_{uv\in E}d(u)d(v)\ge(2m)^3/n^2\). For example, for a uniform oriented edge each endpoint is degree biased, and Jensen's inequality applied to \(d\log d\) gives expected log degree at least \(\log(2m/n)\). Jensen for the exponential then bounds the expected endpoint degree product from below. Nonsimple walks account for \(O(m\Delta)\): a repeat after two steps is a backtrack, and a repeat after three steps closes a triangle.

Two distinct undirected simple three-edge paths with the same endpoint pair and disjoint internals give a six-cycle, which yields at most three such path-pairs. If their common internal vertex is in the same position when both are oriented from the same endpoint, the paths give a square together with an edge from one square vertex to the remaining endpoint. Each square contributes at most \(4\Delta\) such path-pairs. If the shared internal vertex is in different positions, the two paths give two triangles through that vertex. Each vertex \(w\) is in at most \(t d(w)/2\) triangles, so this last case has at most \(O_t(\sum_w d(w)^2)=O_t(m\Delta)\) path-pairs. The number of undirected simple three-edge paths is at most the number of endpoint pairs plus the number of path-pairs with the same endpoints, since \(r\le1+\binom r2\). This proves the displayed inequality.

**Four-cycle count.** In fact \(C_4=O_t(m)\). Call an edge a center if it is in at least \(40t\) squares. For a centered square, pick the center edge \(f\) and call the three-edge path that remains its wing. For each center \(f\), a specified vertex other than its endpoints lies in at most \(2t\) wings: for each position on a wing, the other internal vertex is a common neighbor of two fixed vertices. Consequently, for each centered square we can find a further wing on its center edge avoiding any prescribed set of at most \(12\) vertices other than the center's endpoints.

Fix an edge \(e\). If two wings through \(e\) have otherwise disjoint vertex sets, choose a further wing on the center edge of the first, avoiding all vertices of those two wings except its own endpoints. Then choose a further wing for the second, also avoiding the new internal vertices for the first. The two hexagons obtained intersect just in \(e\) and its endpoints. Thus any two wings through \(e\) share an extra vertex. Choose one such wing. Every square with a wing through \(e\) contains one of its two extra vertices, and there are at most \(2t\) squares through \(e\) and any given extra vertex, by the same codegree count. Hence there are at most \(4t\) such squares for each \(e\). Charge each square that has a center to any wing edge for that center. The remaining squares, which contain no center, number at most \(40t\,m\) by counting through edges. This proves the claim.

**Removing large degrees.** Let \(Z=\{v:d(v)>n^{3/5}\}\). The bound \(\sum_v\binom{d(v)}2\le t\binom n2\) gives \(|Z|=O_t(n^{4/5})\). Write \(r_v=|N(v)\cap Z|\). Then \(\sum_v\binom{r_v}2\le t\binom{|Z|}2\), so \(\sum_v r_v\le n+\sqrt t|Z|\sqrt n=O_t(n^{13/10})\). Isolating \(Z\) loses at most that many edges. In the remainder, \(\Delta\le n^{3/5}\) and \(C_4=O_t(m)\). The three-path inequality first gives \(m=O(n^{4/3})\), since if \(m\ge n^{4/3}\) then \(m n^{3/5}=o(m^3/n^2)\). Thus \(m\Delta=o(n^2)\), and the inequality gives the claimed coefficient. \(\square\)


## A uniform lower bound for every ten-vertex twelve-edge target

For all sufficiently large \(n\),
\[
 f(n;10,12)\ge (2^{-2/3}-o(1))n^{4/3}.
\]
This lower coefficient is \(0.6299605\ldots\). It exceeds the bound for the bounded-codegree hosts in the preceding result, and would suffice for the strict step if any eleven-edge candidate has an unrestricted leading upper coefficient strictly below \(2^{-2/3}\).

**Classification.** Nonbipartite targets have quadratic lower bounds; targets with a square have the \(C_4\) lower bound of order \(n^{3/2}\). A remaining target is bipartite of girth at least six and has cycle rank at least three. The rank-three lemma needs all twelve edges, so no bridge survives, and there cannot be rank greater than three (one could delete an edge of a cycle). If there are two edge-disjoint cycles, both have length six and cover all edges. They must meet, and the number of shared vertices is exactly two, by rank three. The two cycles each give two paths between these vertices. The shortest path from each has length at most three, and their union is a cycle of length at least six. Therefore all four paths have length three. Otherwise the rank-three lemma gives a subdivided \(K_4\), and all four lifted triangles have length six since their lengths sum to 24. The opposite edge lengths coincide, and the three lengths sum to six. The triple \((1,1,4)\) would give a square, so the only remaining options are \((2,2,2)\) and \((1,2,3)\).

**Construction and projection.** Double every vertex of the incidence graph of a [generalized quadrangle of order \((q,q)\)](https://www.combinatorics.org/files/Surveys/ds16/ds16v2-2011.pdf#page=14), with its two copies independent and each old edge replaced by a complete join. The base graph has girth eight, order \(2(q+1)(q^2+1)\), and degree \(q+1\), so the new graph has \(4(q+1)(q^2+1)\) vertices and \(4(q+1)^2(q^2+1)\) edges. Prime orders \(q\) with relative gaps tending to zero and padding with isolates give the asserted lower coefficient for all sufficiently large \(n\).

For a proposed copy of the four-path theta, project its roots to the base graph. If they are at distance three then every length-three walk between them is the same geodesic, by girth eight. Its internal vertices cannot each accommodate four witnesses. Otherwise the projections must be adjacent, since the roots lie on different sides. Every length-three walk between adjacent vertices repeats at least one of the endpoint projections, as a nonrepeating walk would give a square with their edge. The two available spare endpoint copies cannot accommodate four paths.

In the uniformly subdivided \(K_4\), all four roots project to the same side and each fibre admits at most two. If exactly two distinct images occur, the four pairs of roots across the two fibres must use distinct witnesses over the unique common neighbor of the two images. If at least three distinct images occur, every pair of them has a unique common neighbor. These neighbors must coincide, as distinct witnesses for a triple would make a hexagon, and if two of those witnesses already coincide then all three do by uniqueness. Again at least four rooted pairs require witnesses in the same fibre. Both cases are impossible.

For \((1,2,3)\) each lifted triangle is a hexagon, whose projected walk in the base graph has a tree as its support. That tree is a path with three edges. Indeed a closed walk of length six uses each tree edge an even number of times. With each vertex appearing at most twice among the six positions, the support has at least four vertices. The only possibilities on four vertices are the path and the star, and the star center would be visited three times. Thus for each hexagon the two endpoints of the projected path are opposite positions, and the two remaining pairs of equal positions are forced. These required equalities must be consistent across all hexagons, with no fibre containing more than two vertices.

Label the core vertices \(0,1,2,3\), with length-one edges \(01,23\), length-two paths \(0,4,2\) and \(1,5,3\), and length-three paths \(0,6,7,3\) and \(1,8,9,2\). The options for pairs of vertices sharing fibres are as follows. An entry such as \(14,28\) requires equality of the fibres of vertices \(1,4\) and also of \(2,8\).

| Core triangle | First option | Second option | Third option |
| --- | --- | --- | --- |
| \(012\) | \(14,28\) | \(08,49\) | \(02,19\) |
| \(013\) | \(16,57\) | \(05,36\) | \(07,13\) |
| \(023\) | \(27,46\) | \(02,36\) | \(07,34\) |

Combining the first two rows without two distinct required pairs sharing a vertex leaves only \(\{14,28,05,36\}\) and \(\{08,49,16,57\}\). Both conflict with every option in the third row. Hence the remaining target is also avoided. The [independent finite check](scripts/check_ten_vertex_theta_targets.py) enumerates the three bipartite types and verifies that none of their quotients with fibres of size at most two is a tree. \(\square\)


## Cubic norm distance graphs contain the fifteen-edge pattern

For all sufficiently large odd prime powers \(q\) and each \(c\in\mathbb F_q^*\), the graph on \(\mathbb F_{q^3}\) with edges \(xy\) at \(\operatorname{N}_{q^3/q}(x-y)\in\{c,-c\}\) contains \(J=K_{4,4}-e\). The full graph has degree \(2(q^2+q+1)\), so this rules out a full-field template with a nominal edge coefficient of \(1\). It also rules out any union of nonempty sign-paired nonzero norm levels. The argument uses the [function-field Chebotarev theorem](https://liorbarysoroker.wordpress.com/2012/11/27/hardy-littlewood-tuple-conjecture-over-large-finite-fields/) for two cubics over one parameter, including characteristic three.

**Simultaneous cubics.** Write \(f_h(t)=t^3-t-h(t^2-t-1)\), where \(h\) is an indeterminate. We show that some \(h\in\mathbb F_q\setminus\{0,1,2\}\) makes \(f_h,f_{-h}\) both irreducible. Over \(\overline{\mathbb F}_q(h)\) each cubic is irreducible, since its root defines the inverse of the rational map \(t\mapsto (t^3-t)/(t^2-t-1)\), of degree three and separable. The numerator and denominator have no common root, and the derivative at zero is nonzero. For \(f_h\) the discriminant is
\[
 D(h)=5h^4-24h^3+4h^2-12h+4.
\]
It is nonsquare over \(\overline{\mathbb F}_q(h)\). In characteristic five it has odd degree. Otherwise, a square would have the form \((Ah^2+Bh+2)^2\); the \(h\)-coefficient gives \(B=-3\). Outside characteristic three the cubic coefficient forces \(A=4\), and the \(h^4\) and \(h^2\) coefficients would then require the characteristic to divide both \(11\) and \(21\). In characteristic three the \(h^2\) coefficient gives \(A=1\), which conflicts with \(A^2=5\). The same argument holds after \(h\mapsto-h\). Consequently each splitting field has geometric Galois group \(S_3\).

The geometric group of the compositum surjects onto each \(S_3\). A subdirect product of these groups is either the full product, the group of pairs of equal sign, or the graph of an automorphism. This follows by taking the normal subgroups given by the kernels of the two projections into each factor. In the third case its normalizer in \(S_3\times S_3\) is itself, since the center of \(S_3\) is trivial. The arithmetic group normalizes the geometric group, so they agree in that case and trivially in the full product case. In the equal-sign case \(D(h)/D(-h)\) is a square over \(\overline{\mathbb F}_q(h)\), hence a constant times a square over \(\mathbb F_q(h)\) by unique factorization. Its value at zero is one, making that constant a square. Thus the arithmetic group also has equal signs and equals the geometric group.

Each of the three possible groups contains an element that is a three-cycle in both projections. By Chebotarev in this regular compositum, the corresponding Frobenius conjugacy class occurs at a positive proportion of unramified degree-one parameters as \(q\) tends to infinity. The error constant can be taken uniformly here. The splitting curve is the normalization of a component of the locus of six roots of these cubics over the \(h\)-line, restricted to ordered distinct roots for each cubic. Its degree is bounded by Bézout using the six equations of bounded degree, and its genus is bounded by the degree via generic plane projection. We can therefore exclude the three specified values of \(h\) and still find a parameter making both cubics irreducible.

**Embedding.** Every root \(w\) of either specialized cubic is in \(\mathbb F_{q^3}\setminus\mathbb F_q\), with \(f_{\pm h}(t)=\operatorname{N}_{q^3/q}(t-w)\) for \(t\in\mathbb F_q\). Choose \(u\ne0\) with norm \(c/h\), which is possible by surjectivity. Use the four rows \(tu\) with
\[
 t\in\{0,1,-1,h-1\}.
\]
The four parameters are distinct. The three roots of \(f_h\) give three columns \(wu\) adjacent to all rows, because the values at the four parameters are \(h,h,-h,h\); the fourth value uses \(f_h(t)-h=t(t-1)(t+1-h)\). A root of \(f_{-h}\) gives a fourth distinct column, adjacent to the first three rows. The row and column sets are disjoint by irreducibility and the two cubics are distinct. These are the fifteen required edges.

Translations and multiplications by elements of norm \(1\) or \(-1\) act transitively on the host edges. Averaging images of one such copy shows that any \(J\)-free spanning subgraph deletes at least a \(1/15\) fraction of the original edges. This does not bound an arbitrary thinning below Brown's coefficient. Also, for a fixed subgroup of norm-one scalar multiplications whose order is \(o(q^3)\), some translate of the copy projects injectively to its orbit quotient: for each pair of distinct labels and each nonidentity scalar, there is at most one translating vector making the pair lie in the same orbit. This rules out the full orbit-quotient graph at those subgroup sizes. \(\square\)


## Variable-radius extensions of quadratic distance graphs

Let \(Q\) be a nondegenerate ternary quadratic form over an odd field \(\mathbb F_q\), and let \(s\ne0\). Keep all old vertices \(a\in\mathbb F_q^3\) and their edges at distance \(Q(a-b)=s\). Adjoin a set of new vertices, at most one at each label \(x\in\mathbb F_q^3\), with an arbitrary radius \(r_x\in\mathbb F_q\). Keep every old-to-new edge \(ax\) with \(Q(a-x)=r_x\). If the result avoids \(K_{4,4}-e\), then there are \(O(q^{8/3})\) new vertices. This rules out improving the leading coefficient \(1/2\) by this extension with variable radii and fully retained incidence classes. It permits arbitrary edges among the new vertices. It does not cover arbitrary deletions of old or cross edges.

**Sphere pairs.** For two distinct new labels \(x,y\), put \(w=Q(y-x)\), \(r=r_x\) and \(z=r_y\). If \(w\ne0\), their common old neighbors lie in the affine plane perpendicular to \(y-x\), on the binary level of radius
\[
 R=r-\frac{(w+r-z)^2}{4w}.
\]
This follows by subtracting the two sphere equations and projecting onto the perpendicular plane. Put
\[
 D_r(w,z)=(w+r-z)^2+4w(s-r)=4w(s-R).
\]
If \(R\ne0\) and \(D_r(w,z)\) is a nonzero square, take a vector \(d_0\) parallel to \(y-x\) with \(Q(d_0)=4(s-R)\). The two old centers at displacements \(\pm d_0/2\) from the circle center have the entire circle as neighbors, since \(R+Q(d_0)/4=s\). They are distinct and lie off its plane. The binary level is nondegenerate and nonzero and has \(q\pm1\) points. For \(q\ge5\) these give four old rows adjacent to the two old centers and the two new vertices, a \(K_{4,4}\). In particular every eligible new pair with \(w,R\ne0\) must have \(D_r(w,z)\) nonsquare or zero. With \(r=z=s\) we have \(D_r(w,z)=w^2\) and \(R=s-w/4\). Hence there can be only \(O(q^2)\) labels of radius \(s\), by fixing one such label and counting the other labels at distances \(0\) and \(4s\). We discard these labels below.

**Common squared-distance coordinates.** Fix distinct centers \(x,x'\), and write \(d=Q(x'-x)\). For a variable old center \(y\), let \(w=Q(y-x)\), \(w'=Q(y-x')\). Denote the number of \(y\) at prescribed coordinates by \(L(w,w')\). It is always \(O(q)\). If \(d\ne0\), fixing \(w-w'\) fixes the plane perpendicular to \(x'-x\); on this plane the binary form is nondegenerate. Thus \(L(w,w')=q+O(1)\) off the curve
\[
 (w,w')=(dt^2,d(t-1)^2),\qquad t\in\mathbb F_q,
\]
on which the binary radius is zero and the estimate is \(O(q)\). If \(d=0\), fixing \(w-w'\) fixes the pairing with the isotropic direction \(x'-x\). Off the line \(w=w'\), \(Q\) is affine linear with nonzero slope along this direction so \(L=q\). On that line the quadratic restriction has rank one after taking the quotient by the isotropic direction, and \(L=O(q)\).

**Zero pairs.** Let \(U\) comprise the remaining \(M\) new labels. For each center \(x\in U\), view \(D_{r_x}(Q(y-x),z)=0\) as a condition on all \(q^4\) pairs \((y,z)\). Each row has at most \(2q^3\) ones. Two distinct rows have \(O(q^2)\) common ones: for each \(w\), there are at most two roots \(z\), and for each \(z\) the condition in \(w'\) is monic quadratic, with \(L(w,w')=O(q)\) for each choice. Exactly the same reasoning applies to zero radii \(R=0\) at \(w\ne0\) by using \((w+r_x-z)^2-4wr_x=0\). Sum these row indicators and apply Cauchy–Schwarz over the \(M\) selected column labels \((y,r_y)\). The number of ordered pairs of either type is consequently
\[
 O\bigl(Mq^{3/2}+M^{3/2}q\bigr).
\]
Pairs with \(w=0\) contribute \(O(Mq^2)\), using only the coordinate labels.

**Quadratic character correlation.** Let \(\chi\) be the quadratic character with \(\chi(0)=0\). For \(x\in U\) and all \((y,z)\) put \(A_x(y,z)=\chi(D_{r_x}(Q(y-x),z))\), with the entry set to zero when \(z=s\) or \(Q(y-x)=0\). For distinct centers \(x,x'\) the correlation is
\[
 \sum_{y,z}A_x(y,z)A_{x'}(y,z)=
 \begin{cases}
 O(q^{5/2}),&d\ne 0\ \text{and }D_{r_x}(d,r_{x'})\ne0,\\
 O(q^3),&\text{otherwise}.
 \end{cases}
\]
To prove it, write the sum over \(w,w'\ne0,z\ne s\) with multiplicity \(L(w,w')\). The main contribution with constant multiplicity \(q\) is \(O(q^2)\): for each \(z\ne s\), the quadratic in \(w\) has leading coefficient one and discriminant \(16(s-r_x)(s-z)\ne0\), so its character sum over \(w\ne0\) has absolute value at most two. For the error, for each \(w,w'\ne0\) both quadratics in \(z\) are squarefree since \(r_x,r_{x'}\ne s\). For all but \(O(q)\) coordinate pairs the quadratics have no common root in the algebraic closure. In fact for any fixed \(w\), each of the at most two roots \(z\) gives at most two values of \(w'\). The character sum in \(z\) is \(O(\sqrt q)\) off those exceptions by the [Weil bound for multiplicative characters](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35), and at most \(q\) otherwise. This controls the \(O(1)\) multiplicity error by \(O(q^{5/2})\). The eventual \(O(q)\) error on the isotropic line contributes at most \(O(q^3)\).

On the exceptional parabola for \(d\ne0\), take \(A^2=d(r_x-s)\), \(B^2=d(r_{x'}-s)\) in the algebraic closure. Its two sets of roots in \(z\) are
\[
 dt^2+r_x\pm2At,\qquad d(t-1)^2+r_{x'}\pm 2B(t-1).
\]
For each sign pair their difference is linear in \(t\). If this difference vanishes identically, comparing coefficients gives \(d+\epsilon A-\epsilon'B=0\) and \(r_x-r_{x'}-d+2\epsilon'B=0\), hence \((d+r_x-r_{x'})^2=4d(r_x-s)\). This is precisely \(D_{r_x}(d,r_{x'})=0\). In the other case there are at most four exceptional \(t\), so the \(O(q)\) multiplicity error on the parabola is \(O(q^{5/2})\). Even when the difference vanishes identically the bound \(O(q^3)\) holds. This proves the correlation estimate.

**Conclusion.** There are \(O(Mq^2)\) isotropic center pairs, and the earlier zero count bounds the pairs with \(D_{r_x}(d,r_{x'})=0\). The diagonal correlations are at most \(q^4\). Therefore
\[
 \sum_{y,z}\left(\sum_{x\in U}A_x(y,z)\right)^2
 \ll Mq^5+M^2q^{5/2}+M^{3/2}q^4.
\]
Restricting the columns to \((y,r_y)\) with \(y\in U\) by Cauchy–Schwarz bounds the absolute signed sum on \(U\times U\) by
\[
 O\bigl(Mq^{5/2}+M^{3/2}q^{5/4}+M^{5/4}q^2\bigr).
\]
If \(M/q^{8/3}\) is arbitrarily large, then the signed sum and all discarded, zero, and isotropic pairs are \(o(M^2)\). Hence a positive fraction of pairs have \(\chi(D_{r_x}(w,r_y))=1\) and \(w,R\ne0\), contradicting the sphere-pair obstruction. This establishes \(M=O(q^{8/3})\). The added cross edges are \(O(Mq^2)=o(q^5)\). Even allowing new-to-new edges adds only \(O(M^{7/4})=o(q^5)\), by the \(K_{4,4}\) upper bound. \(\square\)


### Stability under edge deletions with a positive proportion of new centers

In the variable-radius model, for every fixed \(\epsilon>0\) there is \(\delta_\epsilon>0\) such that, if there are at least \(\epsilon q^3\) new centers, then every \(K_{4,4}-e\)-free spanning subgraph deletes at least \(\delta_\epsilon q^5\) old or cross edges for all sufficiently large \(q\). The initial new-to-new edges may be arbitrary. This extends the full-incidence obstruction to sparse edge deletions.

**Compatible pairs and cross degrees.** Take either the radius-\(s\) subset of the new labels or its complement, whichever has size \(M\ge\epsilon q^3/2\). In the first case all pairs with \(w\notin\{0,4s\}\) meet the preceding sphere-pair obstruction. In the second case the character estimate and the zero and isotropic bounds give \(\Omega_\epsilon(q^6)\) unordered pairs with \(w,R\ne0\) and \(D_{r_x}(w,r_y)\) a nonzero square. Call these pairs compatible. Each compatible pair determines a nonzero-radius circle \(C\), contained in its two initial cross neighborhoods, and a unique unordered pair of old centers whose distance-\(s\) neighborhoods contain \(C\).

For an old row \(a\), let \(d_0(a)\) be its cross degree before deletions, to the selected new labels. We claim
\[
 \sum_a d_0(a)^3=O(q^9).
\]
Indeed three new centers with independent difference vectors and nondegenerate difference span have at most two common old neighbors. The two radical planes cut out an affine line in a nonisotropic direction, so the remaining quadratic equation has at most two solutions. Three collinear centers number \(O(q^7)\), and have \(O(q)\) common old neighbors, by the two-sphere intersection bound. For three noncollinear centers with degenerate difference span there are \(O(q^8)\) triples and at most \(q\) common neighbors. To count these triples, fix the first center. If the first nonzero difference vector is isotropic there are \(O(q^2)\) choices for it, and then at most \(q^3\) choices for the second. Otherwise vanishing of the \(2\times2\) Gram determinant is one nonzero quadratic condition on the second difference vector, giving \(O(q^2)\) choices. Counting common neighbors of triples and using \(d^3=O(1+\binom d3)\) proves the bound.

Suppose along a sequence that only \(o(q^5)\) old and cross edges are deleted. For any fixed \(K>0\),
\[
 \sum_{a:d_0(a)>Kq^2}d_0(a)^2=O(q^7/K),
 \qquad
 \sum_{a:d_0(a)>Kq^2}d_0(a)=O(q^5/K^2).
\]
In particular, summing \(d_0(a)\) over deleted cross edges incident to old rows \(a\) gives \(o(q^7)\), by splitting at \(Kq^2\) and then taking \(K\) arbitrarily large. The same bound holds when summing over deleted oriented old edges \((a,o)\), with weight \(d_0(a)\). For the high-degree part in this second sum use the original old degree \(O(q^2)\) and the second tail estimate.

**Deleting incidences from the circles.** For a given circle \(C\), call a new vertex good for \(C\) if its original sphere contains all of \(C\) and fewer than \(|C|/10\) of its edges to \(C\) were deleted. If four distinct new vertices are good for \(C\), they have more than \(3|C|/5\) common retained neighbors there, giving \(K_{4,4}\). Thus there are at most three good new vertices per circle.

A compatible pair with a bad new vertex for its circle needs \(\Omega(q)\) deleted incidences to that vertex on the circle. For a fixed deleted cross edge \((a,x)\) there are at most \(d_0(a)\) pairs to which it can contribute: each other new center must originally see \(a\), and for a given pair the circle is fixed. The weighted deletion bound shows that only \(o(q^6)\) compatible pairs are bad for this reason. There remain \(\Omega_\epsilon(q^6)\) compatible pairs with two good new vertices.

For each such pair, at least one of its two old centers has lost at least \(|C|/10\) old edges into \(C\). Otherwise all four columns together retain more than \(3|C|/5\) common old neighbors, again giving \(K_{4,4}\). A fixed oriented deleted old edge \((a,o)\) can be charged by \(O(d_0(a))\) of these pairs. To see this, choose one of the two new centers \(x\) different in coordinate from \(o\); there is at least one. It belongs to the original \(d_0(a)\) neighbors of \(a\). The line from \(o\) to \(x\) must be perpendicular to the circle plane: any sphere containing the circle has center on this normal line, by subtracting sphere equations and using that the circle spans its plane. Since the plane contains \(a\), the line direction determines the plane, and its intersection with the sphere of radius \(s\) at \(o\) determines \(C\). There are at most two other good new centers for that circle. Thus all these pairs would require \(\Omega_\epsilon(q^7)\) weighted charges from old deletions, a contradiction. The sequence argument gives the asserted positive deletion fraction. \(\square\)


### An explicit upper coefficient for arbitrarily thinned independent extensions

Assume in the same variable-radius construction that the new vertices are independent. Allow arbitrary deletions of old or cross edges. Every resulting \(K_{4,4}-e\)-free graph \(G\) satisfies
\[
 e(G)\le(0.502803+o(1))|V(G)|^{5/3}.
\]
The small difference from \(1/2\) is an upper-bound allowance; the argument supplies no construction achieving it.

Let \(M\) denote the number of new labels, \(M_0\) the number of those having radius other than \(s\), and \(r_C,r_O\) the numbers of deleted cross and old edges. If \(M=o(q^3)\) the old sphere graph alone gives the claimed bound up to \(o(q^5)\), so consider sequences with \(M=\Theta(q^3)\). Write \(d_0(a)\) for the original cross degree at an old row \(a\), now to all new labels. The individual sphere sizes are \(q^2+O(q)\). For all but \(o(q^6)\) pairs of new labels their common old neighborhood has size \(q+O(1)\), by the isotropic and zero-radius counts. The exceptional pairs have \(O(q)\) common old neighbors. Therefore
\[
 \sum_a (d_0(a)-M/q)^2=o(q^7).
\]
To see it, count \(\sum_a d_0(a)^2=qM^2+o(q^7)\) through new pairs and use \(\sum_a d_0(a)=Mq^2+O(Mq)\). The same argument applies to any subset of new vertices of order \(\Theta(q^3)\). In particular the weighted deletion sums over cross edges and oriented old edges are bounded by
\[
 W_C\le (M/q)r_C+o(q^7),\qquad W_O\le 2(M/q)r_O+o(q^7),
\]
with weight \(d_0(a)\) at the old end \(a\) of a cross edge and the first vertex \(a\) of a directed old edge. For any \(\eta>0\), on \(d_0(a)>M/q+\eta q^2\) the contribution to either sum is \(o(q^7)\): here \(d_0(a)^2=O_\eta((d_0(a)-M/q)^2)\), and the old degree is \(O(q^2)=O(d_0(a)/\eta)\). On the remaining rows use \(d_0(a)\le M/q+\eta q^2\) and then take \(\eta\to0\).

The compatible unordered pairs number \((2M^2-M_0^2)/4+o(q^6)\). Among pairs of labels with radii other than \(s\), the character estimate gives half the pairs up to \(o(q^6)\), including the case \(M_0=o(q^3)\). The other pairs are all compatible apart from the isotropic and zero exceptions: setting one radius equal to \(s\) makes \(D_r(w,s)=(w-r+s)^2\). As above, group the compatible pairs by their circle \(C\). A group corresponds to the set of all new spheres containing \(C\), with each pair of distinct members compatible, since their distinct centers lie on the same nonisotropic normal line and the same two old centers are available. Let \(k_C\) denote its size.

If \(k_C\ge4\), every four new spheres in the group have lost together at least \(|C|-3\) edges into \(C\), by \(K_{4,4}\)-avoidance. Summing over four-subsets gives a total lost count at least \(k_C(|C|-3)/4\). Equivalently the sum of the two cross losses over every pair in the group is at least \((|C|-3)\binom{k_C}{2}/2\). For \(k_C=2,3\), each pair plus its two old centers loses in total at least \(|C|-3\) edges into \(C\).

Use unit weight on the cross deletions in groups of size at least four, and weight \(1/3\) on both the cross and old deletions in the small groups. A fixed deleted cross incidence \((a,x)\) can appear for at most \(d_0(a)\) compatible pairs, because each partner must originally contain \(a\) and the pair fixes the circle. For a fixed deleted oriented old edge \((a,o)\) in a small group, each noncoincident new label in that group specifies the unique normal line and circle at \((a,o)\), as in the stability proof. If the group has no label at coordinate \(o\), its number of pairs is at most its number of labels. If the old center is also a new label, the number of pairs is at most \(3/2\) times the number of remaining labels. Distinct groups at the same \((a,o)\) share no noncoincident label. Thus the weighted old charges are bounded by \(W_O/2\). The weighted total is at least \((q-O(1))/3\) times the number of compatible pairs. It follows that
\[
 r_C+r_O\ \ge\ \frac{2M^2-M_0^2}{12M}q^2-o(q^5).
\]
Apply the same argument restricted to the \(M_0\) labels of radii other than \(s\), with weight \(1/2\) in the small groups. A small group cannot now contain the coordinate of one of its old centers, because a sphere containing \(C\) with that same center must have radius \(s\). The oriented old multiplicity is at most the cross degree into this subset; hence with weight \(1/2\) the oriented charge is again bounded by half the corresponding \(W_O\). We get \(r_C+r_O\ge M_0 q^2/8-o(q^5)\), with the same displayed bound trivially valid when \(M_0=o(q^3)\).

Put \(\beta=1-M_0/M\), and take the better of these bounds. The minimum over \(0\le\beta\le1\) of
\[
 \max\{(1-\beta)/8,(1+2\beta-\beta^2)/12\}
\]
is \(\tau=(\sqrt{41}-3)/32\), at their intersection. Thus at least \((\tau-o(1))Mq^2\) edges were lost. Put \(\alpha=M/q^3\), and note that the two retained types of edges together start at \((1/2+\alpha+o(1))q^5\). The final normalized edge count is bounded by
\[
 \frac{1/2+(1-\tau)\alpha}{(1+\alpha)^{5/3}}+o(1)<0.502803+o(1).
\]
Differentiation gives its maximum at \(\alpha=(3(1-\tau)-5/2)/(2(1-\tau))\), in \([0,1]\). This proves the estimate. \(\square\)

### Larger ten-vertex lower coefficient on a polarity subsequence

One can strengthen the lower estimate at twelve edges to
\[
 f(n;10,12)\ge(2^{-1/3}-o(1))n^{4/3}
\]
for an unbounded sequence of orders. Use the [polarity graph of the generalized quadrangle](https://web.math.princeton.edu/~naor/homepage%20files/final-hexagons.pdf) at \(q=2^{2j+1}\), which has \(q^3+O(q^2)\) vertices, \((1/2+o(1))q^4\) edges, and contains none of \(C_3,C_4,C_6\). Its two-fold blow-up avoids the same three ten-vertex twelve-edge types proved above for the bipartite base. The first two proofs only need the absence of these three cycle lengths. For the four equal paths, a length-three projection cannot be a closed walk (it would be a triangle), and two different simple length-three paths with the same endpoints give a square, a triangle, or a hexagon according to how they intersect. If the endpoints are nonadjacent every length-three walk is simple; if adjacent any such walk is nonsimple by square-freeness. In the uniform subdivision argument three pairwise distance-two root projections cannot coincide with any of their pair witnesses, by triangle-freeness. For the \((1,2,3)\) case each closed length-six walk in the base has tree support: a nonsimple walk splits into shorter closed walks, and with triangles and squares forbidden these consist of backtracks. Their union has at most three edges and cannot contain a triangle. Thus the same pair-identification table applies. The normalized coefficient of the doubled graph is \(2^{-1/3}\). The geometric gaps in allowed \(q\) prevent this construction alone from giving that coefficient at all orders. \(\square\)


## A variance bound for oriented domino links

The unrestricted matching-deletion estimate improves to
\[
 \limsup_{n\to\infty}\frac{\operatorname{ex}(n,K_{4,4}-M_2)}{n^{5/3}}
 \ \le\ \frac12 A^{2/3}\exp\left(\frac{2B^2}{9A^2}\right)
 \ <\ 0.543923,
 \qquad A=\frac{113}{100},\quad B=\frac18 .
\]
This is above the \(1/2\) lower coefficient for \(K_{4,4}-e\). The improvement uses both orientations of the domino link simultaneously and bounds the covariance with the two supported degree functions.

Use the cut-limit kernels \(W,P,Q\) from (DC.3). Add any unsupported part of \(W\) to \(P\), so \(W=P+Q\). This only relaxes the inequalities. Rescale the kernels so the two pointwise bounds on the squared-degree expressions have right sides \(\beta=1+z\) on the rows and \(\alpha=1-z\) on the columns, where \(z=|a-b|/(a+b)\). We have arranged \(a\ge b\), by transposing and exchanging the supported types if needed. On each row and each column,
\[
 \int (W^2-Q^2/2)\,dy\le\beta,\qquad
 \int (W^2-P^2/2)\,dx\le\alpha.
\]
Write \(d(x)=\int W(x,y)\,dy\), \(\widehat d(y)=\int W(x,y)\,dx\), \(p(x)=\int P(x,y)\,dy\) and \(q(y)=\int Q(x,y)\,dx\). The whole-interval versions of (DC.3) give
\[
 \int(d^2-p^2/2)\le\alpha,\qquad
 \int(\widehat d^{\,2}-q^2/2)\le\beta.
\]
Let \(M=\int W\), \(X=M^2\), \(V=\operatorname{Var}(d)+\operatorname{Var}(\widehat d)\), and \(\Sigma=\int p^2+\int q^2\). The pointwise bounds, integrated and added, give \(\int W^2\le4/3\), because \(P^2+Q^2\le W^2\). Orthogonality of the centered row and column projections gives \(V\le\operatorname{Var}(W)\le s_0=4/3-X\). The whole-interval inequalities give \(\Sigma\ge L+2V\), where \(L=4(X-1)\).

For half of each local bound use \(W^2-Q^2/2\ge(W^2+WP)/2\) on the rows and \(W^2-P^2/2\ge(W^2+WQ)/2\) on the columns. Multiply by \(p(x)\) and \(q(y)\), respectively, and integrate and add. For \(C=Pp+Qq\) this yields
\[
 2M+2z\left(\int p-\int q\right)
 \ \ge\ \int W^2(p+q)+\int WC.
\]
Since \(\int C=\Sigma\), the right side is bounded below by
\[
 M^3+M\Sigma
 -2M\sqrt{V(\Sigma-X/2)}
 -\sqrt{s_0\operatorname{Var}(C)}.
\]
Indeed in the first term expand \(W^2=M^2+2M(W-M)+(W-M)^2\), dropping the last term. The covariance with \(p+q\) sees only the two degree projections and is bounded in absolute value by \(\sqrt{V(\Sigma-X/2)}\), since \((\int p)^2+(\int q)^2\ge M^2/2\). The second covariance is bounded by Cauchy–Schwarz.

For the variance of \(C\), the pointwise inequality \(C^2\le W(Pp^2+Qq^2)\) follows by weighted Cauchy–Schwarz. The row bound gives \(\int WP\,dy\le2\beta-\int W^2\,dy\le2\beta-p^2\), and the column bound gives the analogous estimate for \(WQ\). Hence
\[
 \int C^2\le2(1+z)\Sigma-\int p^4-\int q^4\le2(1+z)\Sigma-\Sigma^2/2.
\]
For \(0\le z\le0.198\) and \(M\ge1.13\), the function \(2(1+z)\Sigma-3\Sigma^2/2\) is decreasing for \(\Sigma\ge L\). In that range \(\Sigma\mapsto 2M\sqrt{V(\Sigma-X/2)}-M\Sigma\) is also decreasing because \(\Sigma-X/2\ge L-X/2> s_0\). Substituting the lower endpoint \(L+2V\) into the latter expression, and \(L\) into the variance bound, gives
\[
 5X-6-2z\ \le\
 2\left(\sqrt{V(7X/2-4+2V)}-V\right)
 +\sqrt{\frac{s_0}{X}\max\{0,2(1+z)L-3L^2/2\}} .
\]
The first term on the right increases with \(V\) (differentiate for \(V>0\)), so replace \(V\) by \(s_0\). Denote by \(g(X,z)\) the left side minus the resulting right side. It increases with \(X\) on \(1.13^2\le X\le4/3\). In fact \(s_0(7X/2-4+2s_0)=(4/3-X)(3X/2-4/3)\) decreases in this interval, the linear part of \(g\) has slope three, and \(s_0\max\{0,2(1+z)L-3L^2/2\}/X\) also decreases. At fixed \(X\), \(g\) decreases with \(z\). The [rational arithmetic check](scripts/check_domino_variance_bound.py) tests \(g((A+B i/1000)^2,(i+1)/1000)>0\) for \(0\le i<198\) whenever the tested \(X\) is below \(4/3\), with the square roots rounded upwards. Since \((A+0.198 B)^2>4/3\), this rules out \(M>A+Bz\) throughout the range of \(z\). For larger \(z\) the latter bound is at least \(\sqrt{4/3}\).

Undoing the kernel normalization gives
\[
 e(L)\le\left(\frac{A+Bz}{\sqrt2}+o(1)\right)\sqrt{ab(a+b)}
\]
for a domino-free link \(L\) with both part sizes large and a bounded side ratio. For ratios outside \([1/2,2]\) the main term of (M.1) gives the same since its coefficient is at most \(\sqrt{2/3}\). The bounded-ratio error is uniform by the cut-limit subsequence argument in (DC.3). Sum the link bounds as in (DC.4), replacing \(A_0,B_0\) there by \(A,B\). The same degree variance estimate yields the stated coefficient, whose upper rounding is checked in the script. \(\square\)


## Growing fibres over a base without a three-by-three biclique

Suppose a \(K_{4,4}\)-free graph \(G\) on \(n\) vertices is partitioned into fibres of maximum size \(b\), and let \(B\) be the graph on the fibres with an edge for each nonempty cross block. Write \(V_j\) for the fibres of size at least \(j\). Then
\[
 e(G)\le \sum_{j=1}^{b}e(B[V_j])+O(b n^{3/2}+b^2n).
\]
In particular, for \(b=o(n^{1/6})\) and \(K_{3,3}\)-free \(B\),
\[
 e(G)\le(1/2+o(1))n^{5/3}.
\]
This also applies to a \(K_{4,4}-e\)-free graph. It extends the bounded-fibre obstruction to a growing maximum size without a pseudorandomness condition on the base.

**Proof.** For an old fibre \(U_i\) and a vertex \(v\), let \(r_i(v)\) count unordered pairs of \(v\)'s neighbors in \(U_i\). Put \(R(v)=\sum_i r_i(v)\), and \(P=\sum_i\binom{|U_i|}{2}\le bn/2\). Two pairs from distinct fibres have at most three common neighbors of all four of their vertices, by \(K_{4,4}\)-avoidance. Counting such pairs through common neighbors gives
\[
 \sum_v\sum_{i\ne j} r_i(v)r_j(v)\le 3P^2.
\]
The same-fibre terms satisfy \(\sum_i r_i(v)^2\le (b^2/2)R(v)\). Write \(S=\sum_vR(v)\). By Cauchy–Schwarz,
\[
 S^2/n\le\sum_vR(v)^2\le3P^2+(b^2/2)S.
\]
Solving for \(S\) gives \(S=O(P\sqrt{n}+b^2n)\). Within each cross block, delete edges incident to vertices with block degree at least two until it is a matching. Every such deletion reduces the sum of the block binomial degrees by at least one, so the total number deleted is at most \(S\). There are also at most \(bn/2\) internal edges. The remaining blocks contribute at most the smaller fibre size each, whose sum over base edges is exactly \(\sum_j e(B[V_j])\).

When the base is \(K_{3,3}\)-free use the Brown–Füredi asymptotic for each \(B[V_j]\), with a uniform additive \(O_\epsilon(|V_j|)\) after allowing \(\epsilon |V_j|^{5/3}\). The identities \(\sum_j|V_j|=n\) and \(\sum_j |V_j|^{5/3}\le n^{5/3}\) give the claim, since the two error terms are \(o(n^{5/3})\) for the stated range of \(b\). \(\square\)


### The larger range \(b=o(n^{2/3})\)

The same leading bound \(e(G)\le(1/2+o(1))n^{5/3}\) holds for \(b=o(n^{2/3})\) over a \(K_{3,3}\)-free base. Moreover, if each nonempty fibre has size tending to infinity uniformly, then \(e(G)=o(n^{5/3})\) in this range.

Use dyadic groups \(A_s\) of fibres with sizes in \([s,2s)\), where \(s\) runs over powers of two. Write \(a_s=|A_s|\) and \(n_s\) for their total physical order. For \(i\in A_s\), let \(\ell_i\) count all physical vertices in the base neighbors of \(i\) in groups \(A_t\) with \(t\le s\). Put \(L_s=\sum_{i\in A_s}\ell_i\). Because the base is \(K_{3,3}\)-free, for any two groups the bipartite incidence of old edges satisfies both unbalanced estimates obtained by counting triples through one part. This includes using two copies of the same group: a \(K_{3,3}\) between the copies could not use the same base vertex on opposite sides, since the loop would be missing. In particular,
\[
 \sum_{i\in A_s}d_{A_t}(i)\ll a_s^{2/3}a_t+a_s.
\]
Multiplying by \(2t\) and summing over \(t\le s\) gives
\[
 L_s\ll a_s^{2/3}n+a_s s.
\]
In the other direction, count triples of \(A_s\) through all lower groups. Then \(\sum_j (d_{A_s}(j)-2)_+^3\ll a_s^3\), so Hölder with the actual fibre sizes \(b_j\) gives another estimate:
\[
 L_s=\sum_{j\in\bigcup_{t\le s}A_t} b_j d_{A_s}(j)
 \ll n+a_s \left(\sum_{j\in\bigcup_{t\le s}A_t} b_j^{3/2}\right)^{2/3}
 \ll n+a_s s^{1/3}n^{2/3}.
\]
The two estimates will control different terms.

In the physical graph a fibre in \(A_s\) sends at most \(O(s\ell_i^{3/4}+\ell_i)\) edges to those neighbors, by the bipartite \(K_{4,4}\) bound with four-sets in the fibre. For example, the sum over its opposite vertices of the fourth power of their degree minus three, with the difference truncated at zero, is \(O(s^4)\). Count every cross block from its larger dyadic group, allowing double counting at equality. Hölder bounds the contribution charged to group \(s\) by \(O(s a_s^{1/4}L_s^{3/4}+L_s)\). Use the first estimate on \(L_s\) in the power term and the second estimate in the linear term. Since \(n_s\ge s a_s\), the result is
\[
 O\!\left(s^{1/4}n_s^{3/4}n^{3/4}
       +n_s s^{3/4}
       +n+\frac{n_s n^{2/3}}{s^{2/3}}\right).
\]
For any fixed dyadic \(K\), summing the first three terms over groups \(s\ge K\) gives \(O(b^{1/4}n^{3/2}+nb^{3/4}+n\log n)=o(n^{5/3})\). In the first term use \(\sum_s s=O(b)\) and \(\sum_s n_s=n\) with Hölder. The last term sums to \(O(n^{5/3}K^{-2/3})\). Internal edges across all fibres cost at most \(bn/2=o(n^{5/3})\).

The blocks between fibres of size below \(K\) have at most \((1/2+o(1))n^{5/3}\) edges by the fixed-size argument. Let \(n\) tend to infinity with \(K\) fixed, then let \(K\) tend to infinity. This gives the claimed leading bound. If all fibres eventually have size at least \(K\), use only the bound for blocks charged to the groups \(s\ge K\) and let \(K\) tend to infinity. \(\square\)


## Rank-three bilinear lifts force the fifteen-edge pattern above the cap scale

Let \(q\) be odd, \(B\) a nondegenerate symmetric bilinear form on \(\mathbb F_q^3\), and \(U\subseteq\mathbb F_q^3\). On the vertices \((x,r)\in U\times\mathbb F_q\) use the adjacency \(r+s=B(x,y)\) for distinct \((x,r),(y,s)\). If this graph is \(K_{4,4}-e\)-free, then
\[
 |U|\le q^2+O(q^{3/2}).
\]
In particular this fully retained lift cannot improve the \(1/2\) leading coefficient. Each vertex has at most \(|U|\) neighbors, so for \(n=q|U|\) the coefficient is at most \(\frac12(|U|/q^2)^{1/3}\).

**Lift criterion.** Given four distinct base labels \(x_1,\ldots,x_4\) and four distinct labels \(y_1,\ldots,y_4\), it suffices that
\[
 B(x_i-x_1,y_j-y_1)=0
 \quad\text{for all }(i,j)\ne(4,4).
\]
Indeed this allows the corresponding entries \(B(x_i,y_j)\) to be written as \(r_i+s_j\), taking \(r_i=B(x_i,y_1)+t\) and \(s_j=B(x_1,y_j)-B(x_1,y_1)-t\). If base labels agree on opposite sides, the two lifted vertices coincide for at most one \(t\) per equal-label pair, because 2 is invertible. Taking \(q>16\) lets us avoid all coincidences. The criterion with all entries zero gives \(K_{4,4}\).

If \(|U|<4q\) there is nothing to prove. Otherwise \(U\) cannot have four collinear points. If it did, take them for the rows in direction \(d\). One of the \(q\) affine planes with direction \(d^\perp\) has at least four labels of \(U\), which can be the columns in the complete version of the criterion.

**Directions with many triples.** A direction is a projective point of \(\mathbb F_q^3\) considered up to scaling. Let \(t_d\) count the affine lines in direction \(d\) with three points of \(U\), and put \(m=|U|\). With no four collinear, the number of unordered pairs in a given direction is at most \(m/2+3t_d/2\). Summing over the \(q^2+q+1\) directions gives
\[
 \sum_d t_d\ \ge\ \frac{m(m-q^2-q-2)}{3}.
\]
Let \(D=\{d:t_d>q\}\). Each \(t_d\le m/3\), and the directions outside \(D\) contribute at most \(q(q^2+q+1)\). Thus
\[
 |D|\ge m-q^2-q-2-\frac{3q(q^2+q+1)}m.
\]

Suppose distinct \(d,e\in D\) are perpendicular. An affine plane with direction \(e^\perp\) contains lines in direction \(d\). Of the \(t_d>q\) rich lines, at most \(q\) can be the entire intersection of \(U\) with their plane of that direction, since there are only \(q\) such planes. Choose a rich line of direction \(d\) with an extra label \(x_4\) in the same \(e^\perp\) plane outside the line. Similarly choose a rich line of direction \(e\) with an extra label \(y_4\) in the same \(d^\perp\) plane. Use the two triples for the other labels in the lift criterion. Orthogonality gives all the required zero entries: each column difference is perpendicular to \(d\), and each row difference perpendicular to \(e\). This proves the existence of the forbidden pattern.

Finally the symmetric matrix \(A\) of orthogonality on projective points, allowing absolute-point loops, satisfies \(A^2=qI+\mathbf 1\mathbf 1^{\mathsf T}\). Two distinct polar lines meet in one point, and a polar line has \(q+1\) points. Therefore the number of ordered perpendicular pairs in \(D\) is at least
\[
 \frac{q+1}{q^2+q+1}|D|^2-\sqrt q\,|D|.
\]
If no two distinct directions are perpendicular, this number is at most \(|D|\). It follows that \(|D|=O(q^{3/2})\), and the previous inequality gives \(m\le q^2+O(q^{3/2})\). \(\square\)


### The rank-three obstruction survives sparse edge deletions

The rank-three lift obstruction holds also in even characteristic. More generally, for every fixed \(\epsilon>0\), if \(|U|\ge(1+\epsilon)q^2\), then for all sufficiently large \(q\) any \(K_{4,4}-e\)-free spanning subgraph must delete at least \(\delta_\epsilon q|U|^2\) edges for some \(\delta_\epsilon>0\). We use disjoint row and column base-label sets for the witnesses, so the height parameter in the lift works in either characteristic.

It suffices to work at \(|U|=\Theta_\epsilon(q^2)\). If \(|U|\) is larger, choose a uniform subset of \(\lceil(1+\epsilon/2)q^2\rceil\) base labels and keep their full fibres. Any deletion set of size \(o(q|U|^2)\) has expected \(o(q^5)\) surviving deletions between distinct fibres, and only \(O(q^3)\) internal edges are even available in the sample. Thus a counterexample with a vanishing deletion fraction on the large set would give one at the bounded scale.

Write \(m=|U|\), and suppose for contradiction that only \(o(q^5)\) edges were deleted. Four distinct collinear base labels \(x_i=x_1+t_i d\) with \(t_1=0\) force many deletions incident to their fibres. For each \(c\in\mathbb F_q\) let \(Y_c=\{y\in U\setminus\{x_1,x_2,x_3,x_4\}:B(d,y)=c\}\). For each \(h\in\mathbb F_q\) the four rows \((x_i,h+t_i c)\) are initially complete to the columns \((y,B(x_1,y)-h)\) for \(y\in Y_c\). To avoid \(K_{4,4}\) at least \(|Y_c|-3\) of these edges must be deleted. Summing over \(c,h\) counts each such deleted edge at most once and yields at least \(q(m-4-3q)\) deletions. Remove the base labels in whose fibres the sum of deleted degrees is at least \(qm/8\). There are only \(o(q^2)\) removed labels. The remaining set \(U_0\) has no four collinear labels, since four remaining fibres together lost fewer than \(qm/2\) incident edges. It still has \(|U_0|\ge(1+\epsilon-o(1))q^2\) at the bounded scale.

For \(U_0\), the direction count gives \(\Omega_\epsilon(q^4)\) rich lines, each containing three labels. Hence some set of \(\Omega_\epsilon(q^2)\) directions each have \(\Omega_\epsilon(q^2)\) rich lines. The projective orthogonality estimate gives \(\Omega_\epsilon(q^3)\) ordered pairs of distinct perpendicular directions \((d,e)\) in this set. For each such pair there are \(\Omega_\epsilon(q^2)\) rich lines \(L\) of direction \(d\) for which the plane of direction \(e^\perp\) through \(L\) has \(\Omega_\epsilon(q)\) labels of \(U_0\). To see this, planes in this parallel class with fewer than a sufficiently small constant times \(q\) labels contain in total too few labels to support all the rich lines; the rich lines in a fixed direction are disjoint. The analogous statement holds for rich lines \(M\) of direction \(e\) in planes of direction \(d^\perp\). For each \(L\) at most three of those \(M\) meet its label triple. After choosing disjoint triples there are \(\Omega_\epsilon(q)\) choices on each side for the extra label in the corresponding plane, excluding the already chosen labels and then the first extra label. The lift criterion gives \(q\) choices of height parameter for each of these configurations. Altogether there are \(\Omega_\epsilon(q^{10})\) witnesses, with bounded counting multiplicity when the labels are specified.

Every plane contains \(O(q)\) labels of \(U_0\): lines in the plane through any one of its labels have at most two other labels each. Fix a lifted edge and its roles in a proposed witness. If its two bases are in the two line triples, there are \(O(q^3)\) choices of perpendicular directions, the lines are determined, and the two extra labels have \(O(q^2)\) choices altogether. If one of its bases is an extra label, the line through the other base is specified by its direction. The perpendicular direction for the remaining line has \(O(q)\) choices and the line must lie in the plane through the fixed extra label with normal given by the first direction. There are \(O(q)\) parallel lines in that plane, and the other extra label has \(O(q)\) choices. In either case the given height fixes the height parameter once the base pattern is chosen. An edge between the two extras is never required. Thus each deleted edge hits only \(O(q^5)\) witnesses. Deleting \(o(q^5)\) edges cannot hit the \(\Omega_\epsilon(q^{10})\) witnesses, proving the asserted positive deletion fraction.

For the full lift, the earlier \(q^2+O(q^{3/2})\) bound itself extends to even characteristic. In the four-collinear case choose the four column bases disjoint from the row bases by pigeonhole. In the perpendicular-direction case set the rich-line threshold to \(q+4\). Choose the first line and extra label as before. In selecting the second rich line exclude those meeting the four row labels and those whose plane contains no extra label outside those four and that line. These exclusions remove at most four lines and one further line per parallel plane. This ensures disjoint bases, without affecting the \(O(q^{3/2})\) bound. \(\square\)


## Counting mixed triples improves the bound under pair-codegree concentration

Suppose \(G\) is \(F=K_{4,4}-M_2\)-free, with average degree \((x+o(1))n^{2/3}\), and its pair codegrees satisfy the average concentration hypothesis (1) above. Then the edge coefficient is less than \(0.514297\) in the limit. This replaces \(0.517010212\) under the same extra hypothesis. It supplies no unconditional comparison at \(k=8\).

Write \(q=n^{1/3}\), \(y=x^3-1\), and assume \(y>0\). Use the trimming in *Concentration in average suffices*. We continue to write \(n\) for the remaining order. The trimmed degrees are \(\Theta(q^2)\), the degree variance is \(o(nq^4)\), the pair-codegree squared error is \(o(n^2q^2)\), and all triple codegrees are \(O(q)\).

**Rich triples and their third moment.** Fix \(\delta>0\). Call \(A\) rich if \(s_A=|N(A)|\ge\delta q\) and set \(M_3=\sum_{A\text{ rich}}s_A^3\). For any pair \(P\), the sets \(N(A)\) for triples \(A\supset P\) of codegree at least five intersect in at most one vertex. Otherwise take two points of intersection and one additional point from each neighborhood to complete \(F\) with the four vertices of the union of the triples. The additional points can avoid the row vertices and each other because the neighborhoods have at least five points. Summing \(\binom{s_A}{2}\) through the three pairs of \(A\) shows that
\(\sum_{A:s_A\ge5}s_A^2=O(q^8)\) using the fourth moment bound of Theorem M.

The identity
\[
 \sum_A s_A(s_A-2)
 =\sum_{u\ne v}\binom{c(\{u,v\})}{3}-\sum_v\binom{d(v)}{3}
 \ \ge\ \left(\frac{x^6-x^3}{6}-o(1)\right)q^9
\]
uses degree concentration with the degree cap in the last term, and convexity in the first. The contribution of \(s_A\ge5\) to the left is \(O(q^8)\). A triple of codegree four can form a \(K_{3,3}\) only with an opposite triple of codegree at most four, because every triple inside a common neighborhood of size at least five has exactly the three original vertices as common neighbors. These low-codegree copies number \(O(q^8)\) by Theorem Q. For \(s_A=3\), the triple \(A\) determines a unique \(K_{3,3}\). The number of those whose other side has codegree below \(\delta q\) is \(O(\delta q^9+q^8)\) by the same theorem. Those with a rich other side number exactly \(\sum_{A\text{ rich}}\binom{s_A}{3}\). Dropping negative terms gives
\[
 M_3/q^9\ \ge\ x^3 y/3-O(\delta)-o(1). \tag{MT.1}
\]

**Choosing the representative rich triples.** For fixed \(\delta\), discard \(o(n^2)\) rich triples so that all their root pairs have codegree \((x^2+o(1))q\), with uniform error for the retained triples. Indeed the number of rich triples touching a bad pair \(P\) is \(O_\delta(c(P)^2/q^2)\) by the disjoint pair packing just proved. The squared codegree error implies that the sum of these bounds on bad pairs is \(o(n^2)\), with the relative tolerance tending to zero sufficiently slowly. Each pair is in only \(O_\delta(1)\) retained triples. As in the representative-triple argument following (1), we can discard another \(o(n^2)\) triples so that the requisite degree errors and pair-codegree deficits on \(S=N(A)\) and the three remaining pair neighborhoods \(T_i\) are \(o(q^3)\), uniformly for retained triples. In detail a vertex belongs to \(O_\delta(d(v)^2)\) such neighborhoods in total, and a pair in the \(S,S\) or \(S,T_i\) sums belongs to \(O_\delta(c(P)^2)\) of them. For the latter count only codegree deficits are relevant, so the multiplicity is \(O_\delta(q^2)\). Averaging gives the claimed exceptional set.

The deterministic packing inequality in *The three pair neighborhoods counted separately* gives, for each such \(A\) and \(\mu_A=xs_A/q\),
\[
 4y(1+y)\le (1+y-\mu_A)^2+o(1).
\]
Here \(\mathbb E[XY]\ge3\mu_A(1+y-\mu_A)-o(1)\) and \(\Pr(X=1)\le\mu_A-\mu_A^2+o(1)\) are enough for its left side, and \(\mu_A\ge x\delta\). Thus uniformly
\[
 s_A/(x^2q)\ \le\ R(y)+o(1),\qquad
 R(y)=1-2\sqrt{y/(1+y)}. \tag{MT.2}
\]
Deleting the exceptional triples from the sum in (MT.1) changes it by \(o(q^9)\), since their codegrees are \(O(q)\).

**Counting triples of codegree two.** Fix a pair \(P=\{a,b\}\) that belongs to a retained rich triple, and put \(U=N(P)\) with \(c=|U|\). The retained rich triples \(P\cup\{z_i\}\) have neighborhoods \(S_i\subset U\), of sizes \(s_i\), with pairwise intersections of size at most one. There are \(O_\delta(1)\) of them. Delete the intersection labels and the labels \(z_i\) from the count on \(U\), costing \(O_\delta(q^2)\) possible triples. This makes the \(S_i\) disjoint for the purpose of counting.

Consider triples in \(U\) meeting at least one selected \(S_i\) but not contained in any of them. We claim that, after subtracting triples contained in omitted rich neighborhoods at \(P\), all but \(O(\delta q^3)+O_\delta(q^2)\) have exactly the two common neighbors \(a,b\). Here the \(O(\delta q^3)\) constant is independent of \(\delta\).

First, \(\sum_{w\in U}d_{G[U]}(w)^2=O(c^2)\). Two vertices of \(U\) of degree at least five inside \(U\) cannot share two neighbors there. Otherwise they and \(a,b\) are four rows, and the shared neighbors together with one additional distinct neighbor of each of the two vertices are four columns giving \(F\). Count the pairs of neighbors of high-degree vertices in \(U\); the other vertices contribute \(O(c)\). For an additional witness \(w\in U\setminus(P\cup\{z_i\})\) of a triple meeting \(S_i\), \(w\) has at most two neighbors in \(S_i\). Thus the triples with such a witness number \(O(c^2)\) per selected \(S_i\). The root \(z_i\) itself never sees any point of \(U\setminus S_i\).

If an additional witness \(w\) outside \(U\) and outside \(P\cup\{z_i\}\) sees two points of \(S_i\), it cannot see any point of \(U\setminus(S_i\cup\{z_i\})\); this is the earlier \(X=2,Y=0\) exclusion. Now fix \(p\in S_i\) and look at additional outside witnesses seeing \(p\) and two vertices of \(U\setminus S_i\). Such a witness is either another rich root at \(P\) or has fewer than \(\delta q\) neighbors in \(U\). The rich witnesses were excluded by omitting triples inside a rich neighborhood. Among the small witnesses, their sets of at least two neighbors in \(U\setminus S_i\) are disjoint except for repeats of the same two-set. If two such sets share a point and admit distinct additional points, these three points and \(p\) are columns, and the witnesses together with \(a,b\) are rows of \(F\). There are no row-column coincidences because the two witnesses are outside \(U\). Consequently the number of distinct pairs in these sets is \(O(\delta q\,c+c)\) per \(p\). Summing over the disjoint \(S_i\) proves the claim.

The number of triples contained in omitted rich neighborhoods summed over \(P\) is \(o(q^9)\), since there are only \(o(n^2)\) omitted rich triples, each participates at three pairs and has \(O(q^3)\) triples in its neighborhood. Every resulting triple of codegree exactly two identifies its unique pair \(P\), so can now be counted without duplication between different \(P\).

For numbers \(a_i=s_i/c\) up to the \(O_\delta(1)\) deletions, write \(t=\sum_i a_i\le1\). At \(P\) the count before the errors is
\[
 \frac{c^3}{6}\left(1-(1-t)^3-\sum_i a_i^3\right)+O_\delta(q^2).
\]
For \(0<r\le1\), put \(W(r)=k r^3+(1-kr)^3\) with \(k=\lfloor1/r\rfloor\). If all \(a_i\le r\), then
\[
 \sum_i a_i^3\le W(r)(1-(1-t)^3).
\]
Indeed for a fixed \(t\) the largest cube sum fills entries of size \(r\) first. On \(kr\le t\le(k+1)r\), its ratio to \(1-(1-t)^3\) has maximum at an endpoint. To check this, put \(h=t-kr\), \(v=1-t\), \(L=1-v^3\), \(Z=k r^3+h^3\). The sign of its derivative is the sign of \(h^2 L-v^2Z\), whose derivative is \(2hL+2vZ\ge0\). The ratios at positive endpoints \(kr\) increase with \(k\). If \(t=kr\) is the last such endpoint before 1, then \(Z/(1-v^3)\le Z+v^3\), since \(Z+v^3\le1\). This proves the stated bound, including the interval starting at zero by continuity. The function \(W\) is nondecreasing because it is the maximum cube sum with sum one and cap \(r\).

Choose any \(r>R(y)\) and use (MT.2). Summing over \(P\) bounds the number \(N_2\) of triples with codegree exactly two from below by
\[
 N_2\ \ge\ \tfrac12(W(r)^{-1}-1)M_3-O(\delta q^9)-o_\delta(q^9).
\]
The factor \(1/2\) results from \(1/6\) times three pairs per retained rich triple. Also the number \(N_3\) of triples of codegree exactly three is at least \(M_3/6-o_\delta(q^9)\), since each triple contained in \(S_A\) has exactly the roots \(A\) as common neighbors and therefore identifies \(A\). Counting incidences with all common neighbors gives
\[
 (x^3/6+o(1))q^9\ge 2N_2+3N_3
 \ge (W(r)^{-1}-1/2)M_3-O(\delta q^9)-o_\delta(q^9).
\]
Send \(n\to\infty\), then \(\delta\to0\) in (MT.1), then \(r\downarrow R(y)\). This yields
\[
 \frac{2y}{1+y}\le W\bigl(1-2\sqrt{y/(1+y)}\bigr).
\]
The left side strictly increases in \(y\), while the right side is nonincreasing. The [rational arithmetic check](scripts/check_mixed_triple_coefficient.py) rules out \(y\ge0.088257\), giving the stated coefficient. \(\square\)


## Minimum degree controls both degree and pair-codegree scales

Let \(F=K_{4,4}-M_2\). If an \(F\)-free graph on \(n\) vertices has minimum degree at least \(c n^{2/3}\), for a fixed \(c>0\), then its maximum degree is \(O_c(n^{2/3})\) and its maximum pair codegree is \(O_c(n^{1/3})\). Thus in an asymptotic upper-bound proof one can obtain both caps from minimum-degree pruning, without separately discarding high-degree vertices or large-codegree pairs. This does not make the codegrees concentrate about a single value.

**Maximum degree.** Fix a vertex \(v\) and write \(B=N(v)\), \(b=|B|\), and \(d_B(x)=|N(x)\cap B|\) for \(x\ne v\). Write \(L=\sum_{x\ne v}d_B(x)\). Each four vertices of \(B\) have at most two common neighbors other than \(v\), since otherwise they form a \(K_{4,4}\) with \(v\). Hence
\[
 \sum_{x\ne v}\binom{d_B(x)}4\le2\binom b4,\qquad
 \sum_{x\ne v}d_B(x)^2=O(b^2\sqrt n+n).
\]
The second estimate follows by bounding the fourth powers by a constant times \(1+\binom{d_B(x)}4\) and applying Cauchy–Schwarz.

Fix \(x\ne v\) and put \(S=N(x)\cap B\). Two distinct vertices \(u,w\notin\{v,x\}\) each seeing at least five vertices of \(S\) cannot share two neighbors in \(S\). Otherwise \(v,x,u,w\) are the rows of \(F\) and the two shared neighbors together with one extra neighbor of \(u\) and a distinct extra neighbor of \(w\) are columns. The threshold five allows us to avoid \(u,w\) as column vertices even when they lie in \(S\). Counting pairs in \(S\) through the high-degree vertices, and bounding the contribution from the vertices with at most four neighbors there, gives
\[
 \sum_{u\notin\{v,x\}} |N(x)\cap N(u)\cap B|^2
 =O(d_B(x)^2+n).
\]
Summing over \(x\), the upper bound is \(O(b^2\sqrt n+n^2)\). On the other hand, the sum of these ordered codegrees without the square is at least \(L^2/b-L\), by counting through vertices of \(B\) using their degrees away from \(v\). If \(L\le 2b\), the desired degree bound follows at once from \(L\ge b(c n^{2/3}-1)\) for sufficiently large \(n\). Otherwise Cauchy–Schwarz bounds the squared sum below by \(L^4/(4b^2 n^2)\). Consequently
\[
 L=O(n\sqrt b+n^{5/8}b).
\]
Since \(L\ge b(cn^{2/3}-1)\) and \(5/8<2/3\), this gives \(b=O_c(n^{2/3})\).

**Maximum pair codegree.** Fix a pair \(\{a,b\}\) and put \(S=N(a)\cap N(b)\), with \(s=|S|\). The same four-row argument with \(a,b\) in place of \(v,x\) shows that each pair in \(S\) can belong to the \(S\)-neighborhood of at most one vertex outside \(a,b\) with at least five neighbors in \(S\). Hence the sum of squared \(S\)-degrees outside \(a,b\) is \(O(s^2+n)\). Adding the two roots and using Cauchy–Schwarz bounds the sum of the degrees of vertices in \(S\) by \(O(s\sqrt n+n)\). It is at least \(s c n^{2/3}\), so \(s=O_c(n^{1/3})\).

For use in coefficient bounds, when \(\operatorname{ex}(n,F)\) exceeds \(a n^{5/3}\) by a positive proportion along some sequence, pass to an induced subgraph maximizing \(e(H)-a|V(H)|^{5/3}\). Its order tends to infinity and deleting any one vertex cannot increase the objective. Hence its minimum degree is at least \(a (N^{5/3}-(N-1)^{5/3})\), of order \(N^{2/3}\). Both caps then apply. \(\square\)

## Four-dimensional lifts containing a full paraboloid

Let \(q\) be odd, \(B\) nondegenerate symmetric on \(V=\mathbb F_q^4\), and \(U\subset V\). The full lift on \(U\times\mathbb F_q\) joins distinct vertices when \(r+s=B(x,y)\). Suppose \(U\) contains \(P=\{(a,Q(a)):a\in\mathbb F_q^2\}\) in a hyperplane \(H\), in affine coordinates with \(Q\) an anisotropic binary quadratic form. For large \(q\), avoidance of \(J=K_{4,4}-e\) implies that \(H^\perp\) is transverse to \(H\) and that every other parallel layer has \(O(q^{3/2})\) labels. Additions across \(o(\sqrt q)\) layers therefore cannot improve the leading \(1/2\) coefficient.

Call a two-dimensional direction rich if one of its affine translates contains four labels. Two perpendicular rich directions give \(K_{4,4}\): for their labels, \(B(x_i,y_j)=B(x_i,y_1)+B(x_1,y_j)-B(x_1,y_1)\), and the two choices of heights can be translated by opposite constants to avoid collisions, excluding at most sixteen constants in odd characteristic. Every two-dimensional direction in \(H\) is rich. A vertical plane contains \(q\) paraboloid points; for a nonvertical direction, completing the square reduces its sections to levels of the binary norm, and a nonzero level has \(q+1\) points. If \(H^\perp\subset H\), a direction in \(H\) containing \(H^\perp\) and its perpendicular would both be rich. Thus \(V=H\oplus\langle e\rangle\) with \(e\in H^\perp\setminus H\). Every two-dimensional direction containing \(e\) is prohibited from being rich since its perpendicular lies in \(H\). Projection along \(e\) therefore places at most three labels counted with multiplicity on any affine line of \(H\).

Fix a layer \(H+he\), \(h\ne0\), with projected label set \(W\subset H\) of size \(m\). For a nonvertical one-dimensional direction \(d\subset H\), let \(W_d\subset H/d\) label lines with at least two points of \(W\), and \(P_d\subset H/d\) label secants of \(P\). For \(w\in H/d\), the direction \(\langle d,e+w\rangle\) is rich if \(W_d\cap(P_d+hw)\ne\varnothing\).

Completing the square along \(d\) gives quotient coordinates \((u,z)\) in which \(P_d\) is described by \(z-\gamma u^2\in C\), with \(\gamma\ne0\) and \(C\) a scalar multiple of the nonzero squares. Anisotropy ensures the induced transverse quadratic coefficient is nonzero. Every nontrivial unnormalized additive Fourier coefficient of \(1_{P_d}\) has magnitude at most \(q\). If the character is nontrivial in \(z\), the coefficient factors as a Gauss sum of magnitude \(\sqrt q\) and a Fourier coefficient of \(1_C\) of magnitude at most \((1+\sqrt q)/2\). For a nontrivial character trivial in \(z\) it vanishes. The sum of squared deviations of the intersection size over all shifts from its mean \(|W_d|(q-1)/(2q)\) is therefore at most \(q^2|W_d|\) by Parseval. At most \(9q^2/|W_d|\) shifts are empty.

Call \(d\) good if it is nonvertical and \(|W_d|\ge40q\). The line cap gives \(\sum_d|W_d|\ge\binom m2/3\), where this sum includes the vertical direction, and \(|W_d|\le m/2\). Thus if \(m\ge40q^{3/2}\), there are more than \(2q^{3/2}\) good directions for large \(q\), by subtracting \(40q(q^2+q+1)+m/2\) from the sum and dividing by \(m/2\). Projective orthogonality in \(H\) has adjacency matrix \(A\) (including loops) with \(A^2=qI+\mathbf1\mathbf1^\top\) and degree \(q+1\). Mixing gives perpendicular good directions \(d,d'\). The \(q\) subspaces \(S=\langle d,e+w\rangle\subset d'^\perp\) correspond to the \(q\) values of \(w\) in a line in \(H/d\). Taking perpendiculars pairs these with the \(q\) subspaces \(\langle d',e+w'\rangle\subset d^\perp\). Fewer than \(q/4\) choices on either side fail the secant test, so some pair is rich.

### A restriction on transverse slopes

For \(w\in H\), let \(Z_w\subset H\) be the intercepts of the affine lines of direction \(\langle e+w\rangle\) passing through at least two labels of \(U\setminus H\). Then
\[
|\{w:|Z_w|\ge3\}|=O(q^2).
\]
There are \(q^3\) possible slopes. This condition alone does not give a bound on the total number of labels.

Fix such a slope and three distinct intercepts. For \(z=(a,t)\), the paraboloid intersection discriminant for direction \(l=(u,v)\) is
\[
F_z(l)=(v-2Q(a,u))^2+4(t-Q(a))Q(u),
\]
with \(Q(a,u)\) the associated symmetric bilinear form. A nonvertical line with nonzero square discriminant is a secant. If some \(z\) is on \(P\), this gives all but \(O(1)\) projective directions in every two-dimensional \(D\subset H\) other than the tangent direction at \(z\), where the linear factor vanishes identically. Otherwise each \(F_z\) is a nonsingular ternary form and the forms from distinct intercepts are nonproportional, by their coefficients of \(v^2\) and \(vu\) and the resulting coefficient \(t-Q(a)\).

Two such forms have proportional restrictions to at most six planes \(D\). A nonzero pencil member vanishing on \(D\) is divisible by its defining linear form and singular. The determinant of the pencil is a nonzero cubic, and each singular member has at most two linear factors. Neither of the restricted forms can vanish identically since the original ternary forms are nonsingular. Also both restrictions can be singular on only \(O(1)\) planes \(D\). A vertical \(D\) gives a nonsingular restriction directly. For nonvertical \(D\), write the affine plane \(z+D\) as a graph of an affine-linear function. Substitution in \(F_z\) and completion of the square show that its restriction is singular exactly when the affine section of \(P\) has centered level zero, that is, when \(z+D\) is tangent to \(P\). For given \(D\) this tangent translate is unique. Tangent planes containing two distinct intercepts have their base points on a translated nonzero level of \(Q\), by requiring incidence with the first intercept, and on an affine line, by prescribing the slope on the intercepts' difference. Anisotropy gives at most two such base points. A vertical difference allows none.

Apply these exclusions to all three pairs. Outside \(O(1)\) exceptional planes \(D\), at least two restricted forms are nonsingular and nonproportional. The count of projective directions in \(D\) where neither gives a nonzero square is \(q/4+O(\sqrt q)\) by the quadratic character bound for the two forms and their product. The product is not a square over the algebraic closure since the two squarefree forms have different root sets. The finitely many zeros and the possible vertical direction affect the count by \(O(1)\). In particular for more than half the directions \(l\subset D\), \(\langle e+w,l\rangle\) is rich, via two extra labels on the line with the corresponding intercept and two on the paraboloid secant.

If \(B(w,w')=-B(e,e)\), the two transverse directions are perpendicular. For fixed \(w\), the partner \(w'\) uniquely specifies the plane \(D=H\cap(e+w')^\perp\), since the nonzero dot product fixes the scalar of \(w'\). Hence only \(O(1)\) partners are exceptional for \(w\). Perpendicularity bijects the \(q+1\) choices \(\langle e+w,l\rangle\subset(e+w')^\perp\) and the corresponding choices for \(w'\). If neither slope regards the other as exceptional, each family has more than half its choices rich, giving a forbidden pair. The ordered dot-product count on the slope set is \(O(s)\), where \(s\) is its size.

On nonzero \(H\), the dot-product graph at value \(-B(e,e)\ne0\) is \(q^2\)-regular and its adjacency matrix satisfies \(M^2=q^2I+q\mathbf1\mathbf1^\top-q\,\operatorname{diag}(J_{q-1},\ldots,J_{q-1})\) with blocks indexed by projective directions. This counts solutions to two linear equations. Its off-constant eigenvalues have magnitude at most \(q\), so the ordered count is at least \(q^2s^2/(q^3-1)-qs\). This yields \(s=O(q^2)\), putting back the possible single zero slope.

If \(U\) is a cap (no three collinear), the rich-plane test is also necessary for \(J\). Its three full rows and three full columns each project to distinct bases, since distinct heights above one base cannot share a neighbor. The differences of the two triples span perpendicular two-dimensional directions, and each fourth projected base must be in the affine plane of its triple. The fourth base also differs from each of its triple by a shared neighbor. The missing edge equation then follows from the same separated bilinear identity. The estimates above use only the sufficient direction of the test.

### Any full affine section of an elliptic quadric

The parallel-layer bound also holds in both characteristics when the retained layer is the complete affine part \(P\) of any projective elliptic quadric in the projective closure of \(H\). In particular, the full lift on Bai's [three-layer cap](https://www.alphaxiv.org/abs/2612.caps-affine-4-space-order-4h.pdf) contains \(K_{4,4}\) for every nondegenerate symmetric form and all sufficiently large \(q=4^h\). The paper's construction retains two complete affine sections of size \(q^2-q\) in distinct parallel layers.

Every two-dimensional direction in \(H\) has an affine translate meeting the quadric in at least \(q-1\) labels: in the pencil through its line at infinity, at most two planes are tangent, by the dual elliptic quadric, and a nontangent plane cuts a conic of which at most two points are at infinity. With \(q-1\) labels there is no problem choosing four disjoint base labels on one side of a perpendicular-plane certificate even in characteristic two. This again forces \(H^\perp\not\subset H\) and the line cap on the projection along \(e\). If \(H^\perp\subset H\), choose a two-dimensional direction in \(H\) containing \(H^\perp\) and its perpendicular, then take disjoint labels from the two large sections. If a projected line had four labels, they would provide four bases in a plane of direction containing \(e\), whose perpendicular has a large section in \(H\); choose four bases disjoint from the first four.

For all but \(O(q)\) of the one-dimensional directions \(d\) in \(H\), the secant-label set \(P_d\subset H/d\) has size \(q^2/2+O(q)\) and nontrivial Fourier coefficients \(O(q)\), with absolute implied constants. Here is the calculation. Write the affine quadric equation as \(Q_0(y)+L(y)+c=0\) with \(Q_0\) homogeneous. In odd characteristic, if \(Q_0\) has rank two then its radical pairs nontrivially with the homogenizing coordinate. The form on its binary complement is anisotropic by ellipticity. The affine quadric is a paraboloid and the earlier calculation applies. Otherwise \(Q_0\) has rank three. Translate to remove \(L\), which leaves a nonzero constant by nondegeneracy of the homogenized form. Exclude the \(O(q)\) isotropic directions. In coordinates orthogonal to \(d\), the secant criterion is that a fixed nonzero multiple of \(R(z)+c'\) is a nonzero square, where \(R\) is a nondegenerate binary form and \(c'\ne0\). The zero locus contributes at most \(q+1\) to any Fourier coefficient. For the quadratic character of \(R(z)+c'\), expand in additive characters, and sum first over \(z\) by the binary quadratic Gauss formula. At any frequency the result is a scalar of magnitude \(\sqrt q\) times a Salié sum \(\sum_{t\ne0}\chi(t)\psi(c't+b/t)\) for some \(b\). Its magnitude is at most \(2\sqrt q\), so the character contribution is \(O(q)\), including at zero frequency.

In characteristic two let \(v_0\) span the radical of the polar form of \(Q_0\). The restriction of a nondegenerate alternating form from the homogenized space to its hyperplane has one-dimensional radical, and \(L(v_0)\ne0\) by nondegeneracy. Exclude the radical direction and the \(O(q)\) zeros of the nonzero homogeneous quadratic \(Q_0\). For each remaining \(d\), substitute \(y=s a+zv_0+td\) with the transverse vector \(a\) chosen to pair nontrivially with \(d\) under the polar form. The equation along the line is
\[
A t^2+\ell(s)t+g(s)+Cz^2+Dz=0,
\]
where \(A\ne0\), \(D=L(v_0)\ne0\), and \(\ell\) is a nonconstant affine-linear function. When \(\ell(s)=0\) the line cannot be a secant. Otherwise it is a secant exactly when
\[
\operatorname{Tr}\!\left(\kappa(s)z+A g(s)/\ell(s)^2\right)=0,\qquad
\kappa(s)=\sqrt{AC}/\ell(s)+AD/\ell(s)^2.
\]
This is the trace criterion for a quadratic, using \(\operatorname{Tr}(\gamma z^2)=\operatorname{Tr}(\sqrt\gamma z)\). Any fixed value of \(\kappa(s)\) occurs at most twice, because \(AD\ne0\). Thus each nonzero frequency in \(z\) receives contributions from at most two \(s\), of magnitude at most \(q/2\) each. When the frequency in \(z\) is zero, every \(s\) has \(q/2\) secant labels except the one zero of \(\ell\) and at most two zeros of \(\kappa\). This gives the same \(O(q)\) Fourier bound and the claimed size.

Now use the original good-direction argument with a sufficiently large fixed threshold \(C_1q\) for \(|W_d|\) and ignore the \(O(q)\) excluded directions. Parseval gives at most \(O(q^2/|W_d|)<q/4\) shifts for which the intersection count falls below half its mean. For \(m\ge C_2 q^{3/2}\) with a sufficiently large absolute \(C_2\), the pair count still gives more than \(2q^{3/2}\) good directions, after charging at most \(O(q)m/2\) for the excluded ones. Choose perpendicular good directions and pair their \(q\) shifts as before. On each chosen direction at least half the mean intersections remain, giving more than four distinct affine planes, since distinct secant cosets in \(H/d\) lie in distinct translates of the mixed direction. Among these one can choose four bases avoiding the four on the other side. This handles characteristic two as well and completes the layer bound.

### The three-norm-level cap in characteristic two

The full height lift on the \(3q^2+4\) cap of [Bierbrauer and Edel](https://doi.org/10.1016/S1071-5797(03)00050-9), for \(q=2^f\) with \(f\) odd, contains \(K_{4,4}\) for every nondegenerate symmetric \(B\). For the trace-polar pairing, avoidance of \(J\) by edge deletion from the full lift requires deletion of at least \(2q\binom{|U|/4}{2}\) edges. This is a fraction \(1/8-o(1)\) of the edges, and does not rule out useful positive-density thinnings.

Put \(K=\mathbb F_{q^2}\), \(E=\mathbb F_{q^4}\), and \(N=\mathrm N_{E/K}\). The cap is \(U=\{0\}\cup\{x:N(x)\in\{1,\omega,\omega^2\}\}\), where \(\omega\) is a primitive cube root in \(K\). For every \(K\)-line direction \(L=dK\) in \(E\), its affine translates each have zero or four labels of \(U\). The central line has zero and one point for each of the three norms since squaring is bijective. For a noncentral line \(x+dK\), the norm along the line is \(A t^2+b t+N(x)\), with \(A=N(d)\ne0\) and \(b\ne0\); the polar form of the anisotropic binary norm on \(E\) over \(K\) has \(K\)-orthogonal complement to \(d\) equal to \(dK\). The equation for norm zero has no solution, so \(\operatorname{Tr}_{K/\mathbb F_2}(A N(x)/b^2)=1\). Consequently a norm \(r\) contributes two solutions precisely if \(\operatorname{Tr}_{K/\mathbb F_2}(A r/b^2)=1\). The three nominated norms sum to zero, so exactly zero or two contribute.

For arbitrary \(B\), take any \(K\)-line direction \(L\). Its perpendicular is a two-dimensional direction over \(\mathbb F_q\), with \(q^2\) affine translates. Since \(|U|=3q^2+4\), one translate contains at least four labels. Choose a four-label \(K\)-line translate of direction \(L\) disjoint from these four bases, since at most four translates meet them. The perpendicular-plane certificate gives \(K_{4,4}\). This proof does not require a self-perpendicular \(K\)-line for arbitrary \(B\).

For the quantitative bound take \(B=\operatorname{Tr}_{K/\mathbb F_q}B_N\), where \(B_N\) is the alternating \(K\)-bilinear polar form of \(N\). Every \(K\)-line is then self-perpendicular for \(B\).

Partition \(U\) into its \(|U|/4\) four-point translates of this self-perpendicular direction. For each unordered pair of parts, perpendicularity makes the edge expression separate, and its \(16q\) lift edges partition into \(q\) edge-disjoint \(K_{4,4}\)'s. Explicitly, choosing one row height determines the other three row heights and the four column heights, and each edge determines this parameter uniquely. The two parts have disjoint base labels. Copies from distinct pairs of parts are also edge-disjoint. At least two edges must be deleted in each copy to avoid \(J\), proving the claim.

## A quadratic imbalance bound for oriented domino links

The unrestricted leading coefficient for \(F=K_{4,4}-M_2\) improves to
\[
\limsup_{n\to\infty}\frac{\operatorname{ex}(n,F)}{n^{5/3}}
\le \frac12(1.1232)^{2/3}<0.540267.
\]
The previous estimate was \(0.543923\). The argument gives a quadratic dependence on link imbalance instead of the earlier affine estimate.

Use the kernels, normalizations and notation of the oriented domino link bound, with \(X=M^2\), \(V=\operatorname{Var}(d)+\operatorname{Var}(\widehat d)\), \(\Sigma=\int p^2+\int q^2\), and \(b=(\int p-\int q)/M\). The earlier whole-interval and pointwise inequalities give \(\Sigma\ge4(X-1)+2V\) and \(V\le4/3-X\). Multiplying the two pointwise inequalities by \(p\) and \(q\), respectively, as before yields
\[
2M+2zbM\ge\int W^2(p+q)+\int W(Pp+Qq).
\]
Here \(W=P+Q\), adding any unsupported mass to \(P\) as in the earlier argument. The second integral is at least \(\int p^3+\int q^3\ge\Sigma^2/M\), by replacing \(WP\) by \(P^2\) and \(WQ\) by \(Q^2\) and applying Cauchy–Schwarz twice. For the first, Jensen in the perpendicular coordinate gives \(\int d^2p+\int\widehat d^{\,2}q\) as a lower bound. For any \(\lambda>0\) this is at least \(2\lambda M(\int dp+\int\widehat d q)-\lambda^2M^3\), from the two nonnegative squared errors about \(\lambda M\). By Cauchy–Schwarz on the two centered degree functions,
\[
\int dp+\int\widehat d q\ge X-\sqrt{V\bigl(\Sigma-X(1+b^2)/2\bigr)}.
\]
Divide by \(M\) and combine the \(b\)-term with the covariance by Cauchy–Schwarz in two dimensions. This gives the necessary inequality
\[
(2\lambda-\lambda^2)X+\Sigma^2/X
-2\sqrt{(\Sigma-X/2)(\lambda^2V+2z^2/X)}-2\le0. \tag{QB.1}
\]

Take \(\lambda=0.89\), \(A=1.1232\) and \(C=0.43\). Whenever \(A^2\le X\le4/3\) and \(0\le z\le1/3\), the left side of (QB.1) is increasing in \(\Sigma\) on the allowed range. Indeed \(V<0.08\), \(\lambda^2V+2z^2/X<0.26\), \(\Sigma-X/2>0.4\), and \(2\Sigma/X>1.5\). Substitute \(s=4(X-1)+2V\) for \(\Sigma\). The result is increasing in \(X\) at fixed \(V,z\) on the same range: the derivative of the polynomial and rational terms is \(2\lambda-\lambda^2+8s/X-(s/X)^2\), with \(0.8<s/X<1.3\), and the derivative of the subtracted square root term is at most \((7/2)\sqrt{0.26/0.4}\). The result is decreasing in \(z\).

The [exact rational certificate](scripts/check_quadratic_domino_envelope.py) verifies positivity for \(X=(A+Cz^2)^2\) whenever this is below \(4/3\). It splits \(z\in[0,1/3]\) into intervals of length \(1/3000\), uses \(X\) at the left endpoint, and uses the right endpoint in the square root. For a positive rational \(r\), the sum \(r(s-X/2)+(\lambda^2V+2z^2/X)/r\) bounds the doubled square root above. Minimizing the resulting quadratic lower bound exactly over \(0\le V\le4/3-X\) gives a strictly positive margin in every nontrivial interval. The script chooses a suitable rational \(r\) numerically and checks the inequality using only rational arithmetic. For \(z\ge1/3\), \(A+C z^2>\sqrt{4/3}\). Thus \(M\le A+Cz^2\) throughout the relevant range. As in the earlier bound, outside ratios between \(1/2\) and \(2\) the original domino estimate suffices since \(A+C/9>\sqrt{4/3}\).

To sum links, put \(T=\operatorname{tr}A_G^4\), \(X_G=\sum_v d(v)^2\), \(\overline d=2e(G)/n\), and \(\Delta=\max_v d(v)\). For two link sizes \(a,b\), \(z^2\sqrt{ab(a+b)}=(a-b)^2\sqrt{ab}/(a+b)^{3/2}\). For an edge \(uv\) use *padded link sizes* \(a=d(u)\), \(b=d(v)\), by adjoining isolated vertices to each part before applying the local estimate. This avoids any monotonicity requirement for the quadratic imbalance term by itself. By the same Cauchy–Schwarz calculation as in (DC.4),
\[
\sum_{uv\in E(G)} z^2\sqrt{ab(a+b)}
\le \sqrt{\Delta/2}\,(X_G-n\overline d^{\,2}).
\]
Together with (M.2) and the weighted sum of the main \(A\)-term, this gives
\[
T\le A nT^{5/8}+ C\sqrt{\Delta}\,n\sqrt T\,u^2+o(T),
\qquad u^2=1-\overline d^{\,2}/\sqrt T.
\]
The local errors are uniform after fixing an asymptotic ratio range, as in (DC.4), and their sum is \(o(T)\) on a positive-density counterexample sequence.

If the claimed extremal coefficient failed, choose \(c_*\) strictly between \(\tfrac12 A^{2/3}\) and the proposed limsup, and take arbitrarily large strict records of \(\operatorname{ex}(n,F)-c_* n^{5/3}\). At a record, deleting any vertex from an extremal graph proves minimum degree at least \((5c_*/3-o(1))n^{2/3}\), which exceeds \(0.9n^{2/3}\) for large \(n\). There is a convenient explicit cap at this minimum degree. For any pair with common neighborhood \(S\) of size \(s=O(n^{1/3})\) by the previous degree cap, vertices outside \(S\) and the roots with at least four neighbors in \(S\) cannot share two neighbors there, by the four-row construction of \(F\). Their total degree into \(S\) is \(O(s^2)\) by counting pairs; vertices of \(S\) also contribute at most \(s^2\) incidences. All other outside vertices contribute at most three each. Hence \(0.9n^{2/3}s\le3n+O(s^2+s)\), giving \(s\le(3/0.9+o(1))n^{1/3}\) uniformly. Summing pair codegrees at a vertex of maximum degree yields \(\Delta\le(3/0.9^2+o(1))n^{2/3}\).

Write \(t=T/n^{8/3}\ge1\) on the record sequence. The link sum gives \(t^{3/8}\le A+(C\sqrt{3}/0.9)u^2+o(1)\) since \(t^{1/8}\ge1\). The coefficient \(K=C\sqrt{3}/0.9\) is strictly below \(3A/4\). Therefore \(\sqrt{1-u^2}(A+Ku^2)^{2/3}\le A^{2/3}\), by \(\log(1-u^2)\le-u^2\) and \(\log(1+Ku^2/A)\le Ku^2/A\). It follows that \(\overline d/n^{2/3}\le A^{2/3}+o(1)\) on the record sequence, contradicting its density.

### One-bit height restrictions on the three-norm cap

Keep only vertices with \(\operatorname{Tr}_{\mathbb F_q/\mathbb F_2}(r)=f(x)\) in the preceding \(3q^2+4\) cap lift, for a binary function \(f\) on the cap. Take \(B=\operatorname{Tr}_{K/\mathbb F_q}(B_N)\), with \(B_N\) the polar form of the norm \(N:E\to K\). The resulting density coefficient is \(\tfrac12(3/2)^{1/3}=0.57235\ldots\) for every \(f\), along these field orders. Thus an avoidance proof for a suitable \(f\) would give a useful lower bound along a subsequence. No such \(f\) has been established. The following necessary condition reduces the search: if the lift avoids \(J\), every K-line direction has only \(O(q^{3/2})\) four-point fibres on which the sum of \(f\) is zero.

Put \(Q=|K|=q^2\) and \(\psi=\operatorname{Tr}_{K/\mathbb F_2}\) composed with \(a\mapsto(-1)^a\). For every \(\xi\ne0\), the sum of \(\psi(B_N(\xi,y))\) over a nonzero norm circle in \(E\) is \(O(\sqrt Q)\). Insert the additive character average for the norm equation. The term with zero multiplier vanishes, and completing the square in the other terms gives, up to sign, a Kloosterman sum in \(K\). In detail, the inner quadratic sum with nonzero multiplier \(t\) is \(-Q\psi(N(\xi)/t)\), since a nonzero norm fibre has \(Q+1\) labels. Thus on \(U\times U\) the matrix \(D_{xy}=\psi(B_N(x,y))\) has squared Gram matrix bound by row sums: \(DD^\top\) has diagonal \(|U|\) and off-diagonal entries \(O(\sqrt Q)\). Hence \(\|D\|=O(Q^{3/4})\). A base pair \(x,y\) is compatible exactly when \((-1)^{f(x)+f(y)}D_{xy}=1\), and a compatible pair of distinct bases contributes exactly \(q/2\) physical edges. Testing \(D\) against the sign vector of \(f\) gives compatibility on half the base pairs up to an \(o(1)\) relative error. Pairs with equal bases contribute only \(O(q|U|)\) edges even if counted. This proves the density claim.

Fix a direction \(dK\). Write \(u=B_N(d,x)\) for the fibre coordinate and \(A=N(d)\). A noncentral four-point fibre consists of two pairs on different norm circles, both pairs having difference \(d u/A\). Indeed the common difference of two roots of the quadratic for a fixed norm is \(u/A\). Thus the fibre is an affine binary plane; the central fibre is also an affine binary plane by the three square roots of the nonzero elements of \(\mathbb F_4\). Consider the noncentral fibres with even \(f\)-sum, a set \(I\) of \(m\) coordinates \(u\). On each choose an anchor \(x_u\), write its four labels as \(x_u+dW_u\) with \(W_u\) a two-dimensional binary space, and put \(\epsilon_u(a)=(-1)^{f(x_u+da)+f(x_u)}\). This is a character of the binary space \(W_u\).

For \(u,v\in I\), compatibility of all row differences with the second fibre has indicator
\[
L_{uv}=\tfrac14\sum_{a\in W_u}\epsilon_u(a)\psi(av).
\]
The four by four block between the two fibres is completely compatible exactly when \(L_{uv}L_{vu}=1\) and \((-1)^{f(x_u)+f(x_v)}\psi(B_N(x_u,x_v))=1\). Distinct such fibres give \(q/2\) actual copies of \(K_{4,4}\) in the height lift by choosing any height of the anchor with its required bit.

The ordered count \(\sum_{u,v\in I}L_{uv}L_{vu}\) is at least \(m^2/16-O(qm)\). To see this, expand the two sums. For \(a\ne0\) occurring in \(W_u\), \(r=Aa^2+ua\) is a difference of two norm labels, so \(r\in\mathbb F_4\), and \(u=Aa+r/a\). For each \(r\), the occurrence coordinate \(u\) is uniquely determined by \(a\). The terms with just one nonzero difference are \(O(qm)\) by additive Fourier orthogonality, because any frequency \(a\ne0\) occurs at most four times and there are \(3m\) occurrences. For two nonzero shifts \(a,b\) with norm differences \(r,s\), the phase simplifies to \(av+bu=s a/b+r b/a\). On \(K^\times\) the corresponding multiplicative convolution has eigenvalues bounded by \(2q\) if \(r,s\) are not both zero, by the twisted Kloosterman bound (or a Gauss sum when one coefficient is zero). Testing against the two signed occurrence vectors bounds each such term by \(O(qm)\). For \(r=s=0\) the contribution is a square and nonnegative. The term with both shifts zero is \(m^2\).

The signed analogue of this ordered count, with the anchor sign \((-1)^{f(x_u)+f(x_v)}\psi(B_N(x_u,x_v))\), is bounded in absolute value by \(O(Q^{3/4}m)\). Indeed expanding the indicators converts it to \(1/16\) times the bilinear sum of \(D\) against the signs on all \(4m\) labels in these fibres. The phase identity uses \(B_N(d,d)=0\) and the definition of \(u,v\). Consequently the count of completely compatible ordered blocks is at least \(m^2/32-O(q^{3/2}m)\). Removing the diagonal still leaves a \(K_{4,4}\) if \(m\) exceeds a sufficiently large constant times \(q^{3/2}\). This proves the necessary condition.

There is an elementary obstruction to demanding odd parity on *every* fibre of *every* direction. These blocks form a Steiner \(2\)-\((3Q+4,4,1)\) design, since every pair lies on a unique affine \(K\)-line. If all blocks have odd parity, each has exactly three cross-color pairs, giving \(n_0n_1=|U|(|U|-1)/4\), so \((n_0-n_1)^2=3q^2+4\). This is impossible for \(q=2^f\), \(f\ge5\) odd: writing \(3q^2+4=4x^2\) would make \((x-1)/2\) and \((x+1)/2\) consecutive integers of product \(3\cdot2^{2f-4}\). The odd factor must be one or three and cannot give such a large product with its neighboring integer. This rules out perfect parity and does not show that any direction has more than \(O(q^{3/2})\) even fibres.

One can exclude the usual bounded-degree trace choices for \(f\) with this pairing. In fact, suppose that on each nonzero norm level \(c\), \(f(x)=\operatorname{Tr}_{K/\mathbb F_2}(P_c(x))\) with \(P_c\) a polynomial in two \(K\)-linear coordinates of \(E\), of degree bounded independently of \(q\). The polynomials themselves may vary with \(q\), and \(f(0)\) may be arbitrary. Then the one-bit height lift contains \(K_{4,4}\) for all sufficiently large \(q\).

Write \(\overline x=x^Q\) for conjugation over \(K\), and \(C=\{\gamma:N(\gamma)=1\}\). Fix two distinct nonzero norm levels \(r,s\), with square roots \(a,b\in K\). For \(x=a\gamma\), \(y=b\gamma t\), \(\gamma,t\in C\), let \(w=x+y\) and set \(x'=w\overline x/\overline w\), \(y'=w\overline y/\overline w\). They have the same respective norms, sum to \(w\), and lie on the same affine \(K\)-line as \(x,y\), since \((x+x')/w=x/w+\overline{x/w}\in K\). For \(t\ne1\) the four labels are distinct. Indeed, equality \(x=x'\) would imply \(x/y\in K\), and \(C\cap K^\times=\{1\}\). The four therefore form a fibre of the type with two points on each of these two circles. Conversely each such fibre is counted four times, by selecting \(x,y\) on its two levels. The case \(t=1\) concerns the central fibres and is omitted.

For fixed \(t\) the four labels are fixed norm-level scalars multiplied by \(\gamma\), and those on the same circle have scalar ratio in \(C\). A \(K\)-linear coordinate of a label is a linear combination of \(\gamma,\gamma^{-1}\), since the two coordinates can be obtained by linear combinations of the label and its conjugate. Consequently the parity sum on the four labels is the trace of a bounded-degree Laurent polynomial on the norm-one torus whose constant coefficient is zero: the constant terms cancel on each norm circle when \(\gamma\) is multiplied by a fixed element of \(C\). Coefficients at opposite exponents are conjugate by construction. Replace pairs of even powers by their square roots using trace invariance and this conjugacy. After reduction either the polynomial vanishes, giving sign \(+1\) for all \(\gamma\), or it has an odd-order pole at zero or infinity. In the latter case it is not Artin–Schreier modulo a constant and the additive character sum over the torus is \(O(\sqrt Q)\), with constant depending only on the degree bound. Thus for each \(t\ne1\) the signed parity sum is at least \(-O(\sqrt Q)\), and among all \((\gamma,t)\), \(t\ne1\), a positive fraction has even parity. Dividing by four and averaging over the \(Q+1\) directions gives \(\Omega(Q)\) even fibres in one direction, contradicting the necessary bound above.

### Definable height thinnings for the trace-polar pairing

There is a stronger obstruction covering arbitrary fixed first-order vertex thinnings, with parameters, of the same full graph with \(B=\operatorname{Tr}_{K/\mathbb F_q}B_N\). For every fixed \(\varepsilon>0\), such a thinning retaining more than \((1+\varepsilon)q^3\) vertices contains \(K_{4,4}\) for all sufficiently large \(q\). At orders \(\Theta(q^3)\) it therefore cannot improve the leading coefficient \(1/2\) for \(J\)-avoidance. This result concerns induced thinnings of the height fibres, with all edges between retained vertices present whenever the original rule gives them.

For the coefficient, use Fourier decomposition in the height coordinate of the full adjacency matrix, temporarily including loops. On the trivial character the base matrix is all ones. On each nontrivial character it is the base matrix with entries \(\psi(cB_N(x,y))\) for some nonzero \(c\in\mathbb F_q\) (in characteristic two negating the height frequency leaves it unchanged). The Gram estimate for \(D\) above applies uniformly in \(c\), giving operator norm \(O(q^{3/2})\). Thus every induced thinning of order \(n\) has
\[
e=\frac{n^2}{2q}+O(q^{3/2}n).
\]
Deleting the loops costs only \(O(n)\) in this estimate. The coefficient at \(n\asymp q^3\) follows from \(n\le(1+o(1))q^3\) for a \(J\)-free definable thinning.

To prove the containment statement, suppose that a sequence of counterexamples exists. We use the rational-point form of Galois stratification for pseudofinite fields, as stated in [Quintero, Lemma 3.1](https://hexagonmath.org/pdf/2612.10246v1#page=7), and the usual asymptotic counting theorem of [Chatzidakis–van den Dries–Macintyre](https://people.maths.ox.ac.uk/bays/mtpsf/ChDrMa92.pdf). Pass to a nonprincipal ultraproduct \(F\) of the fields \(\mathbb F_q\) on that sequence. Interpret \(K,E\) as fixed-degree field extensions in coordinates, and write \(C=\{x:N_{E/K}(x)=1\}\) as a two-dimensional torus over \(F\). For the algebraic parameter space, all maps below are maps of \(F\)-varieties, using these coordinate restrictions of scalars.

For each radial \(K\)-line and each height, there are three possible nonzero base labels, one of each norm. The number of cells is \(q(q^2+1)\). There are at most \(q\) retained labels with base zero. A cell with \(j\ge1\) retained labels supplies at least \(j-1\) pairs. The excess vertex count therefore gives \(\Omega_\varepsilon(q^3)\) pairs of two retained vertices with the same radial line and height. After passing to a subsequence fix two nonzero norm levels \(r\ne s\) supporting this many pairs. For square roots \(a^2=r,b^2=s\) in \(K\), each such pair is uniquely of the form \((a\gamma,h),(b\gamma,h)\) with \((\gamma,h)\in C\times\mathbb A^1\). The retained-pair parameter set has full algebraic dimension three in the pseudofinite field. This follows either from the counting theorem or by observing that any fixed proper algebraic closed subset has only \(O(q^2)\) points along the sequence.

On each of these two norm cylinders, Galois stratification describes the retained set as a finite union of rational-point images of geometrically integral finite étale covers of smooth locally closed strata. The proper strata can be avoided at both labels simultaneously, as their inverse images under \(\gamma\mapsto a\gamma,b\gamma\) on the cylinders are proper. Choose one parameter \((\gamma,h)\) in the retained-pair set outside those strata, and choose rational cover points over the two retained labels. In the following construction it matters that the two chosen strata are open in their cylinders.

For \(\eta,t\in C\) define \(P(\eta,t)\) to be the ordered four labels \(x=a\eta,\ y=b\eta t,\ w\bar x/\bar w,\ w\bar y/\bar w\) with \(w=x+y\), as in the preceding calculation. This is defined on an open and specializes at \(t=1\) to the two radial labels repeated. Put
\[
u_\ell=\sqrt a+\sqrt b\,\ell,\quad u_k=\sqrt a+\sqrt b\,k,\qquad
\eta'=\eta\frac{u_\ell^2}{u_k^2}\frac{N(u_k)}{N(u_\ell)}
\]
for \(\ell,k\in C\). The norm of \(\eta'\) is one. The two ordered groups \(P(\eta,\ell^2)\), \(P(\eta',k^2)\) lie in parallel affine \(K\)-lines, as their directions have representatives \(\eta u_\ell^2\), \(\eta' u_k^2\) differing by a \(K\)-scalar. These directions are self-orthogonal under \(B\). Give the four row labels \(x_i\) the heights \(h+B(x_i-x_1,y_1)\), and give the four column labels \(y_j\) the heights \(B(x_1,y_j)-h\). This satisfies the full separated edge equation. At \((\eta,\ell,k,h)=(\gamma,1,1,h)\), all eight labels specialize to the two chosen retained vertices, as \(B\) vanishes on their radial line and the characteristic is two.

The parameter space \(C^3\times\mathbb A^1\) is smooth and geometrically integral. Restrict it to the open where the formulas hold and the eight labels lie in the two chosen open strata of their norm cylinders, keeping the specialized point. Pull back the eight corresponding finite étale covers and take their fibre product. This finite étale cover has an \(F\)-point above the specialized point, using the two chosen certificate points repeatedly. Its connected component containing this point is geometrically integral: geometric components of a smooth connected \(F\)-scheme are disjoint, permuted transitively by Galois, and a rational point fixes its component. It dominates the parameter open since it is a nonempty component of a finite étale cover. The failure of distinctness or of distinct affine lines is a proper closed locus in the parameter space. For distinct lines it suffices to specialize \(\ell=1,\ k\ne1\) before restricting, giving a central and a noncentral line; the distinctness of the four labels holds for each noncentral group. Removing the bad locus from the dominating component leaves a nonempty geometrically integral variety. It has an \(F\)-point since \(F\) is pseudofinite and hence PAC. The eight retained vertices at this point are distinct and give \(K_{4,4}\), contradicting the ultraproduct of the avoidance statements.

### Robustness for arbitrary pairings on the three-norm cap

For any nondegenerate symmetric pairing, making the full three-norm lift \(J\)-free by deleting edges costs at least a \(1/88-o(1)\) fraction of its edges. The stronger packing bound above still applies to the trace-polar pairing.

Again write \(Q=q^2=|K|\). Call a two-dimensional \(\mathbb F_q\)-direction \(D\subset E\) exceptional if \(N(D)\subset k\mathbb F_q\) for some \(k\in\mathbb F_4^\times\). We show that every nonexceptional direction can supply at least \((3/44-o(1))Q\) disjoint four-label blocks, each in one of its affine translates. For a \(K\)-line direction this is already true by its exact partition into \(|U|/4\) blocks. Suppose \(D\) is not a \(K\)-line. A basis over \(\mathbb F_q\) is then a basis of \(E\) over \(K\), and the leading norm form in these two coordinates is an irreducible binary form over \(K\). If the leading norm form and its \(q\)-conjugate are nonproportional, they have no common projective root: conjugating a putative root over \(K\) would give both roots. Thus on any affine translate the norm equation for a given level and its \(q\)-conjugate have no common curve component. Bézout gives at most four points for each nonzero norm level. The special label zero does not cause an issue: the central translate then has at most thirteen labels, and its contribution \(O(1)\) may be ignored here.

If the two leading forms are proportional, \(N(D)\subset c\mathbb F_q\) for some \(c\in K^\times\). Because \(D\) is not exceptional, \(c\mathbb F_q\) contains none of the three nonzero norm levels. For a noncentral translate \(y+D\), take the relative trace of the norm equation after dividing by \(c\). The resulting equation in \(D\) has a nonzero linear part, since \(D\) is self-orthogonal and hence self-perpendicular for the nondegenerate form \(\operatorname{Tr}_{K/\mathbb F_q}(B_N/c)\), and \(y\notin D\). On the resulting affine \(\mathbb F_q\)-line the original equation has nonzero quadratic leading coefficient, by anisotropy. This gives at most two labels per nonzero level. The central translate has only the zero label. These bounds give an absolute cap of twelve labels per translate apart from the one irrelevant possible thirteen.

We now count ordered pairs of distinct labels with difference in \(D\). Fix nonzero \(v\in D\), set \(n=N(v)\), and count the labels \(x,x+v\) at nonzero norm levels \(r,s\in\mathbb F_4^\times\). The element \(x/v\) must have norm \(r/n\) and relative trace \(1+(r+s)/n\) over \(K\). For \(n\notin\mathbb F_4^\times\), this trace is nonzero. If \(r=s\), the two solutions exist exactly when the absolute trace of \(r/n\) in \(K\) is one. For \(r\ne s\), put \(k=r+s\). There are two ordered choices of \(r,s\) for this \(k\), and for each the two solutions exist exactly when the absolute trace of \(k/(n+k)\) is one. Indeed the root criterion is the trace of \(r n/(n+k)^2\), and on writing \(z=n/k\) it reduces in the trace to \((r/k+\sqrt{r/k})/(z+1)=1/(z+1)\), since \(r/k\in\mathbb F_4\setminus\mathbb F_2\). Thus the pair count at \(v\), away from the three special norms, is
\[
\sum_{k\in\mathbb F_4^\times}
\left(2\mathbf 1_{\operatorname{Tr}(k/n)=1}
      +4\mathbf 1_{\operatorname{Tr}(k/(n+k))=1}\right).
\]

On each projective \(\mathbb F_q\)-slope of \(D\), \(n\) ranges bijectively over \(c'\mathbb F_q^\times\) for some \(c'\), by the square scaling law. If \(c'/k\notin\mathbb F_q\), the first trace test holds on \(q/2+O(1)\) values by nontriviality of the relative trace coefficient on \(\mathbb F_q\). For the second, taking relative trace of \(1/(1+(c'/k)t)\), \(t\in\mathbb F_q\), gives a rational function with two distinct simple poles over the algebraic closure. Hence its absolute trace is one on \(q/2+O(\sqrt q)\) values by the additive character bound. If the direction's norm image lies in one projective class, nonexceptionality ensures that it differs from all three special classes, so the estimates hold for all slopes. Otherwise for each \(k\) at most two slopes have \(c'/k\in\mathbb F_q\): the homogeneous binary quadratic condition defining this locus is nonzero. Discarding the \(O(1)\) exceptional slopes and summing gives at least \((9-o(1))Q\) ordered pairs over \(D\setminus\{0\}\).

If a translate has \(j\) labels, its contribution is \(j(j-1)\). Thus \(\sum j(j-3)\ge(3-o(1))Q\) since \(\sum j=3Q+4\). For \(j\le12\), \(j(j-3)\le44\lfloor j/4\rfloor\) by inspection, and the possible thirteen-label central translate contributes \(O(1)\). Taking disjoint four-label blocks gives the stated count.

The perpendiculars of the \(Q+1\) distinct \(K\)-line directions form a spread of pairwise disjoint two-dimensional subspaces apart from zero. At most \(O(q)\) of these are exceptional: their nonzero vectors lie among the \(3(q-1)(Q+1)\) vectors with norm in the three special multiplicative classes, and each subspace contains \(Q-1\) such vectors. Choose a \(K\)-line whose perpendicular is nonexceptional. The first direction gives \((3/4+o(1))Q\) disjoint four-label blocks and the second gives at least \((3/44-o(1))Q\). Of their block pairs only \(O(Q)\) share a base label, since the blocks within each family are disjoint. For each disjoint pair there are \(q\) different full \(K_{4,4}\) height certificates. A graph edge is used by at most two certificates, according to its two orientations between the two block families, and each certificate must lose at least two edges. Thus there are at least \((9/176-o(1))q^5\) deletions, which is the claimed fraction of \((9/2+o(1))q^5\) edges.

## Support capacity lowers the unrestricted coefficient below 0.537827

The two orientations of a domino-free link share the capacity of the same kernel point by point. Incorporating this constraint improves the unconditional upper bound for \(F=K_{4,4}-M_2\) to
\[
\limsup_{n\to\infty}\frac{\operatorname{ex}(n,F)}{n^{5/3}}
\le \tfrac12(1.1156)^{2/3}<0.537827.
\]
This does not meet the \(1/2\) lower coefficient for \(J\).

Use the oriented link normalization again. Let \(p,q\) below denote the two *mean* support degrees, \(p_2,q_2\) their second moments, \(P_0=\sqrt{1+z}\), \(Q_0=\sqrt{1-z}\). Pointwise support degrees are at most \(P_0,Q_0\) respectively, by Jensen in the squared row and column inequalities. Thus \(p+q=M\), and \(p_2\le P_0p,\ q_2\le Q_0q\). The whole-interval inequalities give
\[
p_2\ge2(X-1+z),\qquad q_2\ge2(X-1-z),
\]
and \(p_2\ge p^2,q_2\ge q^2\). As before \(\Sigma=p_2+q_2\ge4(X-1)+2V\). Write \(\sigma_p=p_2-p^2,\ \sigma_q=q_2-q^2\) and let \(K_r,K_c\) be the covariances of the support degree with the full degree on the two respective parts. Define the residual variance \(R=\operatorname{Var}(W)-V\), so \(R+V\le4/3-X\).

For clarity write \(p(x),q(y)\) for the support functions inside integrals. Since \(P+Q=W\), \(p(x)\le P_0,\ q(y)\le Q_0\) gives
\[
\int W p(x)q(y)\le P_0\int P q(y)+Q_0\int Q p(x).
\]
The right side is \(P_0(Mq+K_c-q_2)+Q_0(Mp+K_r-p_2)\). The left is at least \(Mpq+qK_r+pK_c-\sqrt{R\sigma_p\sigma_q}\), by projecting onto the row and column degree functions and applying Cauchy–Schwarz to the remaining kernel. On the other hand, before taking the last covariance bound in (QB.1) we have
\[
2+2z(p-q)/M
\ge(2\lambda-\lambda^2)X+2\lambda(K_r+K_c)+\Sigma^2/X .
\]
Add four times the capacity inequality, in the direction putting the new expression on the right, and apply Cauchy–Schwarz to the two covariances and the residual. The result is the necessary inequality
\[
(2\lambda-\lambda^2)X+\Sigma^2/X-2-2z(p-q)/M
 +4[Mpq-M(Q_0p+P_0q)+Q_0p_2+P_0q_2]
\le\sqrt{(4/3-X)H},
\]
where
\[
H=(2\lambda-4(Q_0-q))^2\sigma_p+
  (2\lambda-4(P_0-p))^2\sigma_q+16\sigma_p\sigma_q.
\]
If \(D\) is the larger of the two squared coefficients, then \(H\le Dv+4v^2\) with \(v=\Sigma-p^2-q^2\).

Take \(\lambda=0.9,\ \tau=0.215,\ A=1.1156,\ C=0.425\). Bound the right side by \(\tau(Dv+4v^2)+(4/3-X)/(4\tau)\). On the left use \(Q_0p_2+P_0q_2\ge Q_0\Sigma+(P_0-Q_0)\max(q^2,2(X-1-z))\). This leaves a necessary quadratic inequality in \(\Sigma\), with leading coefficient \(1/X-4\tau<0\) for \(X\ge A^2\). Its minimum on the allowed interval is at one of
\[
\max\bigl(4(X-1),\,\max(p^2,2(X-1+z))+\max(q^2,2(X-1-z))\bigr),
\qquad P_0p+Q_0q .
\]
The [exact interval certificate](scripts/check_domino_support_capacity.py) shows strict positivity at both endpoints for all feasible \(p\) and \(z\in[0,1/3]\) on the boundary \(M=A+Cz^2\) whenever \(M^2\le4/3\). Scaling all kernels by the same factor in \([0,1]\) preserves the required row, column and whole-interval inequalities, so a higher \(M\) would also give feasibility on the boundary. For \(z\ge1/3\) the earlier domino bound applies since \(A+C/9>\sqrt{4/3}\). This proves the quadratic envelope.

Now apply the padded-link summation used for (QB.1). In the record argument the minimum degree exceeds \(0.895n^{2/3}\), since \(5A^{2/3}/6>0.895\). The explicit cap there gives \(\Delta\le(3/0.895^2+o(1))n^{2/3}\). The constant \(C\sqrt3/0.895<3A/4\), so the variance loss absorbs the sum of quadratic imbalance terms exactly as in the earlier proof. The strict numerical comparisons and the local endpoint check are included in the certificate.

## Receiver incidences for the matching deletion

Here is an additional unrestricted local inequality after minimum-degree pruning. Let \(G\) be \(F=K_{4,4}-M_2\)-free with minimum degree at least \(c n^{2/3}\), for fixed \(c>0\), and write \(q=n^{1/3}\). Fix any family \(\mathcal A\) of triples of codegree at least five. For a pair \(P\), set \(U_P=N(P)\), let \(h_P=|\{A\in\mathcal A:A\subset U_P\}|\), and let \(N_2\) be the number of triples of codegree exactly two. Then
\[
N_2 \ge
 \sum_{A\in\mathcal A}\ \sum_{Q\in\binom{N(A)}2}\bigl(c(Q)-3\bigr)-O_c(q^8).
\tag{RI.1}
\]
In addition, if all triples in \(\mathcal A\) have width at least \(\delta q\) for fixed \(\delta>0\), then
\[
N_2 \ge \frac16\sum_P
 \left[c(P)^3-\bigl(c(P)^2-6h_P\bigr)^{3/2}\right]
 -O_{c,\delta}(q^8).
\tag{RI.2}
\]
These count the receiver side of the rich orientations. The inequalities alone do not remove the main \(n^{5/3}\) coefficient gap.

For (RI.1), choose \(Q=\{p,q'\}\subset N(A)\) and \(x\in N(Q)\setminus A\). The large-neighborhood exclusion gives \(|N(x)\cap N(A)|=2\). For every pair \(P\subset A\), the mixed-neighborhood exclusion therefore says that \(N(P\cup\{x\})\) is exactly \(Q\) except possibly for the third vertex \(z\) of \(A\). If that exceptional vertex is present, \(G[N(z)]\) contains the four-cycle between \(P\) and \(Q\), and \(x\in N(Q)\). The neighborhood graph \(G[N(z)]\) is \(J_{\rm dis}\)-free in the notation of Theorem F. Its first codegree inequality there bounds its number of four-cycles by \(O(d(z)^2)\), since \(\binom j2-j\ge\frac13\binom j2\) for \(j\ge4\). The pair-codegree cap gives only \(O_c(q)\) choices for \(x\) for each such four-cycle, so the total exceptional terms are \(O_c(q^8)\) by the degree cap. Given a nonexceptional output triple, \(Q\) is its common pair, and after choosing which vertex is \(x\) the other pair \(P\) is fixed. The common neighborhoods of two large triples containing \(P\) intersect in at most one vertex. So at most one \(A\) is possible for each choice of \(x\). There are three choices, giving (RI.1).

For (RI.2), fix the receiver pair \(P\). The triples of \(\mathcal A\) within \(U_P\) form a linear triple system, since two sharing a pair would have large common neighborhoods both containing \(P\), contrary to the intersection restriction. Their pairs cover \(3h_P\) distinct edges of the complete graph on \(U_P\). Every triple containing a covered edge other than the original triple of that edge is a codegree-two triple identifying \(P\), except the already counted \(O_c(q^8)\) exceptional incidences globally. This follows by taking the covered pair as the pair from \(A\) in the preceding argument. The triples with no covered edge are triangles in the complementary graph with \(\binom{c(P)}2-3h_P\) edges. The triangle bound \((2e)^{3/2}/6\) follows from the trace of the cube of its adjacency matrix and the Frobenius norm. Subtract the exceptional and original triples, use \(\binom{c(P)}3=c(P)^3/6+O(c(P)^2)\), and sum. The \(O(q^8)\) error also absorbs the original triples and the binomial corrections using the pair cap.

## A local matching property for the adjacent deletion

Let \(F'=K_{4,4}-S_2\) with the deleted edges incident. Fix a four-cycle in an \(F'\)-free host, with opposite pairs \(P,Q\), and form the auxiliary bipartite graph between the additional common-neighbor sets of \(Q\) and \(P\), discarding both roots and any vertices belonging to both sets. If both parts have at least two vertices, its edges form a matching. Otherwise a vertex with two neighbors on the opposite side together with a second vertex on its own side would extend the original four-cycle to \(F'\), with both missing entries incident to that second vertex. In a bipartite host no discarding of overlap is needed, because the sets are in opposite parts. In contrast, for matching-deletion avoidance the analogous extension edges are pairwise intersecting.

For the adjacent deletion there is an unrestricted estimate
\[
\operatorname{ex}(n,F')\le 2^{-2/3}n^{5/3}+O(n^{4/3}).
\]
It has the same upper coefficient as the standard estimate for \(K_{3,4}\), and is too large for the target comparison. To prove it, first fix any triple \(B\) of codegree \(s\ge4\). If \(s\ge5\), any outside common neighbor of a pair \(Q\subset N(B)\) would extend four columns of the triple to \(F'\), so \(c(Q)=3\). If \(s=4\), outsiders adjacent to both vertices of \(Q\) must lie in \(N(B)\setminus Q\), so \(c(Q)\le5\). In either case \(Q\) is in the common neighborhood of at most \(\binom53\) such triples, and \(\sum_{B:c(B)\ge4} c(B)^2=O(n^2)\).

Prune at fixed threshold \(n^{2/3}/4\), and let \(N\) be the remaining order and \(d(v)\) the remaining degrees. For a remaining vertex \(v\), write \(b_v=\sum_{x\ne v} c(v,x)\) and \(e_v=\sum_{B\subset N(v),\,|B|=3}(c(B)-3)_+\). All codegrees are now in the remainder. Double counting gives
\[
 \sum_{x\ne v}\binom{c(v,x)}3
 \le 2\binom{d(v)}3+ e_v,\qquad
 \sum_v e_v=O(N^2).
\]
Use \(6\binom j3\ge(j-2)_+^3\), Jensen, and the concavity of the cube root at \(2d(v)^3\) to get
\[
 b_v\le 2N+2^{1/3}N^{2/3}d(v)+O(N^{2/3}e_v/d(v)^2).
\]
The minimum-degree threshold makes the sum of the errors \(O(N^{8/3}/n^{4/3})\). Writing \(\bar d\) for average degree in the remainder, \(\sum_v b_v=\sum_v d(v)(d(v)-1)\ge N\bar d(\bar d-1)\). The quadratic gives \(e(G_{\rm rem})\le2^{-2/3}N^{5/3}+O(N^{4/3})\), and the pruning loss \((n-N)n^{2/3}/4\) is absorbed by the leading term. The empty remainder is immediate.

## Additive height lifts in characteristic two

Let \(q=2^f\), with \(f\ge2\), let \(B\) be any symmetric \(\mathbb F_q\)-bilinear form, and let \(U=u_0+W\) be an affine binary subspace of its ambient space. The graph has vertices \((x,r)\in U\times\mathbb F_q\) and edges between distinct vertices when \(r+s=B(x,y)\). If \(|U|>q^2\), this graph contains \(K_{4,4}\). More precisely, writing \(N=|U|\), every \(J\)-free spanning subgraph must delete at least \(2q\binom{N/4}{2}\) edges, a fraction \(1/8-o(1)\) of the full graph as \(q\to\infty\).

To prove this, let \(H=\{x\in W:B(x,x)=0\}\). Symmetry and characteristic two make \(x\mapsto B(x,x)\) binary linear, so \(\dim H\ge\dim W-f\ge f+1\). The restriction of \(B\) to \(H\) is alternating. There are independent binary vectors \(a,b\in H\) with \(B(a,b)=0\). In fact, if \(\dim H>f+1\), the kernel of \(B(a,-)|_H\) has dimension at least two for any nonzero \(a\), and contains \(a\). If \(\dim H=f+1\) and there is no such pair, then \(B(a,-)|_H\) is onto \(\mathbb F_q\) for every nonzero \(a\). Consequently every nonzero binary linear functional \(\lambda\) on \(\mathbb F_q\) gives a nondegenerate scalar alternating form \(\lambda\circ B\) on \(H\).

An odd value of \(\dim H\) contradicts this. In even dimension \(f+1\), one has \(f\ge3\), and the Pfaffian of the matrix of \(\lambda\circ B\) is a binary polynomial in the \(f\) coordinates of \(\lambda\), of degree at most \((f+1)/2<f\). In characteristic two the determinant is the square of the sum of products over pairings, since permutations with a cycle of length at least three cancel in opposite orientations and the diagonal is zero. Thus singularity is the vanishing of this polynomial. Every monomial of degree less than \(f\) has even sum on the binary cube, since it omits some variable. The number of zeros is even by summing one plus the polynomial, so the zero at \(\lambda=0\) cannot be its only zero.

The binary plane \(L=\langle a,b\rangle\) above satisfies \(B(L,L)=0\). Given distinct cosets \(x+L,y+L\) in \(U\), the cross-pairings satisfy
\[
B(x+u,y+v)=B(x,y)+B(u,y)+B(x,v).
\]
For each \(t\in\mathbb F_q\), give the vertex over \(x+u\) height \(t+B(u,y)\), and the vertex over \(y+v\) height \(t+B(x,y)+B(x,v)\). This gives \(q\) edge-disjoint \(K_{4,4}\) copies for the coset pair, partitioning its cross edges. Different unordered coset pairs use disjoint edges. At least two edges must go from each of these complete blocks to avoid \(J\). There are \(q\binom N2+O(qN)\) edges in the graph, giving the fraction asserted above. The same proof applies to a base subset of density \(\rho>3/4\) in \(U\), since at least \((\rho-3/4)N\) of the cosets are then complete. This leaves smaller-density base subsets and more substantial edge thinnings open.

## A spectral variance bound strengthens the matching-deletion coefficient

The unconditional bound improves to
\[
\limsup_{n\to\infty}\frac{\operatorname{ex}(n,K_{4,4}-M_2)}{n^{5/3}}
<\tfrac12(557/500)^{2/3}<0.537313.
\]
The gap to the \(1/2\) lower bound for the fifteen-edge pattern remains open.

For the normalized oriented links in the support-capacity argument, multiply the capacity inequality by \(\gamma>0\) in place of four. The same Cauchy–Schwarz calculation bounds the variance term by \(\sqrt{(4/3-X)H}\), where \(H\) is at most \(Dv+\gamma^2v^2/4\) and \(D\) is the larger of \((2\lambda-\gamma(Q_0-q))^2\) and \((2\lambda-\gamma(P_0-p))^2\). The tested left side is
\[
 (2\lambda-\lambda^2)X+\Sigma^2/X-2-2z(p-q)/M+
 \gamma[Mpq-M(Q_0p+P_0q)+Q_0\Sigma+(P_0-Q_0)\max(q^2,2(X-1-z))].
\]
Subtract \(\tau(Dv+\gamma^2v^2/4)+(4/3-X)/(4\tau)\). The resulting quadratic in \(\Sigma\) is concave for \(X\ge A^2\) since its leading coefficient is \(1/X-\tau\gamma^2/4\). The same two endpoint tests in the [exact rational certificate](scripts/check_domino_support_capacity.py) give \(M\le A+Cz^2\) for \(A=557/500,\ C=18/25,\ \lambda=253/250,\ \gamma=4573/1000,\ \tau=24/125\). The certificate retains the earlier bound as a separate check.

Write \(G\)'s adjacency matrix as \(L\), and put \(T=\operatorname{tr}L^4,\ X_G=\sum_v d(v)^2,\ d=\overline d\). In an orthonormal basis beginning with \(n^{-1/2}\mathbf1\), write \(L\) in blocks \(\bigl(\begin{smallmatrix}d&b^{\mathsf T}\\b&R\end{smallmatrix}\bigr)\), and put \(B=\|b\|^2=X_G/n-d^2\). Squaring the block matrix and using the Frobenius norm gives
\[
T=(d^2+B)^2+2\|db+Rb\|^2+\|bb^{\mathsf T}+R^2\|_F^2
\ \ge\ (d^2+B)(d^2+2B).
\]
Indeed, the difference is \(4\|Rb+(d/2)b\|^2+\operatorname{tr}R^4\). Set \(r=X_G/(n\sqrt T)\) and \(s=1-d^2/\sqrt T\). The inequality gives \(r(2r-1+s)\le1\), and since \(r\ge1-s\), it implies \(r\le1-s/4\). Substitution of \(1-s/4\) into the product yields \(1+s/4-s^2/8\ge1\).

In the padded-link sum keep \(X_G\) in both terms instead of using \(X_G\le n\sqrt T\). The preceding weighted sums give
\[
T\le A T^{1/8}X_G+C\sqrt{\Delta}(X_G-nd^2)+o(T).
\]
Along strict records used to test the extremal coefficient, the minimum degree exceeds \(0.89n^{2/3}\), so the same explicit cap gives \(\Delta\le(3/0.89^2+o(1))n^{2/3}\). For \(t=T/n^{8/3}\ge1\) and \(K=C\sqrt3/0.89\) it follows that
\[
t^{3/8}\le Ar+K(r-1+s)+o(1)\le A+\tfrac{3K-A}{4}s+o(1).
\]
Here \(K<4A/3\), which the certificate also checks. Thus \(d/n^{2/3}=\sqrt{1-s}\,(t^{3/8})^{2/3}\le A^{2/3}+o(1)\), with a strict asymptotic loss whenever \(s\) stays bounded away from zero, by the logarithm inequalities of the preceding quadratic bound. This gives the non-strict upper bound by taking strict records of \(\operatorname{ex}(n,F)-c_*n^{5/3}\) for \(c_*>\tfrac12 A^{2/3}\) if a larger limsup were possible.

If the limsup equals \(\tfrac12 A^{2/3}\), take strict records with \(c_*\) tending to that value from below to obtain a sequence attaining it and still having the same minimum-degree cap. On this sequence \(s\to0\) and
\[
 \left\|L^2-\frac{d^2}{n}\mathbf1\mathbf1^{\mathsf T}\right\|_F^2
 =T-2d^2X_G/n+d^4\le T-d^4=o(n^{8/3}).
\]
By Cauchy–Schwarz the off-diagonal entries satisfy the average concentration hypothesis (1). The mixed-triple bound would then give coefficient below \(0.514297\), a contradiction. This rules out equality at the displayed constant.

## A global bound on extra labels above a full elliptic quadric

In the four-dimensional height lift with the complete affine section \(P\subset H\) of a projective elliptic quadric and a nondegenerate symmetric pairing, \(J\)-avoidance implies
\[
 |U\setminus H|=O(q^{11/6}).
\]
The lift on the labels in \(H\) is rank three and has at most \(q^2+O(q^{3/2})\) base labels by the [rank-three bound](#rank-three-bilinear-lifts-force-the-fifteen-edge-pattern-above-the-cap-scale), which applies in both characteristics. Hence the edge coefficient in the full lift is at most \(1/2+o(1)\).

Put \(V=H\oplus\langle e\rangle\) with \(e\in H^\perp\), as in the [parallel-layer bound](#any-full-affine-section-of-an-elliptic-quadric). Every affine line of the projection onto \(H\) contains at most three projected labels counted with multiplicity.

Write \(E=U\setminus H\), \(m=|E|\), and let \(L=O(q^{3/2})\) bound the number of extra labels in any nonzero layer of the \(e\)-coordinate. Each affine line in the full four-dimensional space contains at most three labels. Indeed, for its direction \(d\), choose a two-dimensional direction \(D\subset d^\perp\cap H\). It is rich by completeness of \(P\), and four labels on the line would make \(D^\perp\) rich as well.

Call \(w\in H\) heavy when at least 60 lines of direction \(\langle e+w\rangle\) carry at least two labels of \(E\). Write \(S\) for the heavy slopes excluding zero, and \(s=|S|\). A light slope accounts for at most 177 cross-layer pairs and any single slope accounts for at most \(m\), using the three-point line cap. The zero slope likewise accounts for at most \(m\). The cross-layer pair count is at least \(\binom m2-mL/2\). Therefore, if \(m\) exceeds a sufficiently large constant times \(q^{3/2}\), then \(s=\Omega(m)\). The slope estimate proved below shows that there are \(O(s)\) ordered pairs \((w,w')\in S^2\) with \(B(w,w')=-B(e,e)\).

For each \(w\in S\), partition \(E\) by the \(q\) values of \(x\mapsto B(e+w,x)\). This gives at least \(m^2/(2q)-m/2\) unordered pairs with difference perpendicular to \(e+w\). Cross-layer pairs among these have slopes \(w'\) with \(B(w,w')=-B(e,e)\). The light slopes lie in a plane of \(H\), so they contribute at most \(177q^2\) such pairs for each \(w\). The heavy slopes contribute \(O(m)\) pairs per \(w\) on average, by the \(O(s)\) ordered-pair bound and the cap of \(m\) per slope. Slope zero is excluded by \(B(e,e)\ne0\).

For the same-layer pairs in the average, let \(a_d\) count such pairs of direction \(d\) in the projective plane of \(H\), and let \(b_{d'}\) count members of \(S\) with projective direction \(d'\). Then
\[
 \sum_d a_d\le mL/2,\quad \max_d a_d\le m,\qquad
 \sum_{d'} b_{d'}=s,\quad \max_{d'} b_{d'}\le q.
\]
The bound on \(a_d\) follows by partitioning each layer into lines and using the three-point cap. A same-layer pair is perpendicular to \(e+w\) exactly when \(d\) is perpendicular to the projective direction of \(w\). The projective orthogonality matrix on \(H\) has degree \(q+1\) and off-constant spectral norm \(\sqrt q\), as above. Thus its incidence estimate bounds the average same-layer contribution by
\[
 O(mL/q)+\frac{\sqrt q}{s}\|a\|_2\|b\|_2
 \le O(mL/q)+O\!\left(qm\sqrt{L/s}\right).
\]
Together with the cross-layer estimate and \(s=\Omega(m)\), this gives
\[
 m^2/q=O\bigl(q^2+m q^{1/2}+m^{1/2}q^{7/4}\bigr).
\]
Comparing the three terms proves \(m=O(q^{11/6})\).

### The slope estimate in both characteristics

For a slope \(w\), its intercepts are the points \(z\in H\) where its occupied lines meet \(H\). Fix 60 intercepts from the definition of a heavy slope. For a direction \(l\) in \(H\), each intercept \(z\) for which \(z+l\) is an affine secant of \(P\) supplies a four-label witness of direction \(\langle e+w,l\rangle\), using its two labels outside \(H\) and the two points of \(P\) on that secant. We show that, outside \(O(1)\) two-dimensional directions \(D\subset H\), a strict majority of the projective directions \(l\subset D\) have at least six choices of intercept with secants on distinct lines.

For odd \(q\) and the paraboloid, the previous discriminant calculation gives the individual and pairwise secant fractions for 30 intercepts, outside \(O(1)\) planes. The off-paraboloid discriminants are nonsingular and pairwise nonproportional, with at most \(O(1)\) shared singular restrictions per pair. Intercepts on the paraboloid give all but \(O(1)\) secants in each nontangent plane. The same majority argument below therefore applies. In the other odd case the full quadric has affine equation \(Q_0(z)+c=0\), where \(Q_0\) is nondegenerate ternary and \(c\ne0\). Put \(F_z=Q_0(z)+c\) and \(\ell_z(l)=2Q_0(z,l)\). The discriminant for the secant at \(z\) is
\[
 \ell_z(l)^2-4F_z Q_0(l).
\]
If \(F_z=0\), all but \(O(1)\) directions of a plane \(D\ne\ker\ell_z\) give secants. Indeed a direction with nonzero discriminant and \(Q_0(l)\ne0\) gives two distinct affine roots. Otherwise the ternary discriminant form is nondegenerate: the matrix determinant lemma gives its determinant as that of \(-4F_z Q_0\) times \(c/F_z\). Two of these forms can be proportional only when the intercepts are equal or opposite. To see this, subtract the rank-one terms after scaling. Since their difference has rank at most two, the coefficients of \(Q_0\) agree. Proportional rank-one terms then give \(z'=\alpha z\) and \(F_{z'}=\alpha^2 F_z\), so \(\alpha^2=1\). The zero intercept has no other proportional representative. Keep 30 intercepts of distinct types, allowing all \(F_z=0\) intercepts as separate types. The type here only identifies proportional forms of nonzero \(F_z\).

For any pair of the retained nondegenerate forms, restrictions to \(D\) can be proportional on only \(O(1)\) planes, by the singular-pencil argument for the paraboloid. Likewise both restrictions can be singular on only \(O(1)\) planes: the dual conics are nondegenerate and distinct, so have at most four common points over the algebraic closure. Outside these exceptional directions, at most one retained nondegenerate form is singular on \(D\). For each remaining form the individual secant fraction is \(1/2+O(q^{-1/2})\). For each pair, the joint secant fraction is \(1/4+O(q^{-1/2})\) by the quadratic character bound, since the two squarefree binary forms are nonproportional and their product is not a square. Directions with \(Q_0(l)=0\) contribute only \(O(1)\) exceptions in each \(D\) because nondegenerate ternary \(Q_0\) has no totally singular plane.

For characteristic two, write the affine equation as
\[
 Q_b(h)+A z_0^2+z_0+c=0,\qquad (h,z_0)\in\mathbb F_q^2\times\mathbb F_q.
\]
Here the last axis is the radical of the polar form of the homogeneous quadratic part \(Q_0\), the binary polar form \(B_b\) is nondegenerate, and the linear term along the radical was scaled to one. Translation in the binary coordinates absorbs their linear term. If \(A=0\), ellipticity makes \(Q_b\) anisotropic. For the intercept \(z=(h,z_0)\) put \(F_z=Q_b(h)+A z_0^2+z_0+c\) and \(\ell_z(l)=l_3+B_b(h,l_{\rm bin})\), where \(l_{\rm bin}\) denotes the first two coordinates of \(l\). Away from the zeros of \(Q_0(l)\) and \(\ell_z(l)\), the secant condition is
\[
 \operatorname{Tr}_{\mathbb F_q/\mathbb F_2}\!\left(F_z Q_0(l)/\ell_z(l)^2\right)=0 .
\]
The directions omitted per plane \(D\) are \(O(1)\), except for \(D=\ker\ell_z\). In fact \(Q_0\) cannot vanish identically on a plane: such a plane would contain the radical by vanishing of the binary polar form. This is impossible when \(A\ne0\), and anisotropy of \(Q_b\) excludes it when \(A=0\). Again an intercept with \(F_z=0\) gives almost every secant. Keep 30 distinct types, where a nonzero type is \((\ell_z,F_z)\). The intercepts of each such type have the same \(h\) and satisfy a quadratic equation for \(z_0\), hence number at most two.

On a plane \(D\ne\ker\ell_z\) choose coordinates \(l=u+t v\) with \(\ell_z(u)=1\), \(\ell_z(v)=0\), \(v\ne0\). The trace is the trace of an affine-linear function of \(t\) with linear coefficient
\[
 \sqrt{F_z Q_0(v)}+F_z B_{Q_0}(u,v).
\]
Its vanishing is equivalent to singularity of the projective section on the affine plane \(z+D\). In coordinates \((u,v,1)\) the radical of the restricted polar form is generated by \((0,1,B_{Q_0}(u,v))\), so singularity means \(Q_0(v)+F_z B_{Q_0}(u,v)^2=0\).

Each pair of inequivalent nonzero types has only \(O(1)\) planes with both coefficients zero. For planes \(D\) containing the radical axis of \(Q_0\), the singularity equation reduces to the quadratic \(Q_b(v_{\rm bin})+A B_b(h,v_{\rm bin})^2=0\). Its polar form is nonzero, so there are at most two such projective directions. The other planes have direction \(l_3=B_b(\xi,l_{\rm bin})\) for a unique \(\xi\in\mathbb F_q^2\). Completing the square by translating the binary coordinates by \(h+\xi\) shows that singularity is the equation
\[
 Q_b(\xi)+B_b(\xi,h)+A B_b(\xi,h)^2+A z_0^2+z_0+c=0.
\]
This plane conic in \(\xi\) is nondegenerate when \(F_z\ne0\), since its homogenized radical has binary coordinate \(h\) and quadratic value \(F_z\). If two intercepts have different \(h\), subtracting their equations confines common zeros to at most two affine lines. Each meets the first conic at most twice. If their \(h\) agree and the types differ, the two equations differ by a nonzero constant. We can therefore discard \(O(1)\) planes so that at most one retained nonzero type has a vanishing linear coefficient.

On any remaining \(D\), the trace functions of two nondegenerate types with distinct poles are asymptotically uncorrelated. In the affine coordinate with one pole at infinity, a quadratic polynomial inside the trace can be replaced by a linear polynomial, as in the displayed coefficient calculation. Equivalently, subtracting a rational function of the form \(g^2+g\) removes the double pole and leaves a nonzero simple pole. Thus the sum of two trace arguments with distinct poles still has simple poles, and the additive character bound gives \(O(\sqrt q)\) for the signed sum over projective directions. Their joint secant fraction is \(1/4+O(q^{-1/2})\).

For different linear forms \(\ell_z,\ell_{z'}\) with the same pole on \(D\), the reduced trace sum can have vanishing linear coefficient on only \(O(1)\) planes \(D\). To check it, let \(v\) span their common kernel in \(H\), and let \(t_0\ne0\) satisfy \(\ell_{z'}|_D=t_0\ell_z|_D\). This ratio specifies \(D\). Write \(B_{Q_0}(-,v)=a\ell_z+b\ell_{z'}\); this is possible since the form on the left vanishes on \(v\). Also \(a,b\) are not both zero, since \(v\) is not the radical axis, where \(\ell_z\) takes value one on a normalized generator. The combined numerator parameter is \(F_z+F_{z'}/t_0^2\). The zero parameter happens for at most one ratio. Otherwise a vanishing reduced coefficient requires
\[
 F_z b^2t_0^4+\bigl(F_z a^2+F_{z'}b^2+Q_0(v)\bigr)t_0^2+F_{z'}a^2=0,
\]
which is a nonzero polynomial of degree at most four. This accounts for \(O(1)\) further planes per pair.

For types with the same linear form globally, the displayed linear coefficient on \(D\) is a binary-linear function of \(\sqrt{F_z}\), with kernel of size at most two. The exceptional case where both coefficients of this binary-linear map vanish requires \(D\) to contain the radical axis and \(Q_0(v)=0\), giving at most two planes for that linear form by the vertical-plane calculation. Hence for any remaining \(D\) there are at most half as many colliding unordered pairs as retained nonzero types. All other pairs have nontrivial trace sum and the joint secant fraction is \(1/4+O(q^{-1/2})\).

In either characteristic, discard the \(O(1)\) directions \(l\) that are parallel to a difference of two retained intercepts. This makes the lines \(z+l\) distinct. If at least six retained intercepts lie on \(P\), they all provide secants except for \(O(1)\) directions \(l\) in each nonexceptional plane. Otherwise at least 24 nondegenerate nonzero types remain. If there are \(h_0\ge24\) such types, the number of their secants for a uniformly chosen \(l\subset D\) has mean \(h_0/2+o(1)\) and variance at most \(h_0/2+o(1)\), counting the possible colliding pairs in characteristic two. Chebyshev's inequality gives fewer than half the directions with fewer than six secants, proving the majority assertion.

Now consider \(w,w'\) with \(B(w,w')=-B(e,e)\). For fixed \(w\), the plane \(D=H\cap(e+w')^\perp\) determines \(w'\), so only \(O(1)\) partners are exceptional. Excluding exceptions from either slope, perpendicularity pairs the \(q+1\) choices of \(l\subset D\) with the \(q+1\) choices for \(w'\) in \(H\cap(e+w)^\perp\). Both have a strict majority of eligible choices, giving a perpendicular pair. Fix one of the four-label witnesses for \(w'\). Its two labels outside \(H\) lie on at most two occupied lines of direction \(e+w\). Its two labels on \(P\) lie on at most two secant lines of direction \(l\). Since the six candidates for \(w\) use distinct occupied lines and distinct secant lines, one avoids all four fixed labels. This gives \(K_{4,4}\) with disjoint bases in either characteristic. Therefore under \(J\)-avoidance every orthogonal slope pair involves an exception, and there are \(O(s)\) such ordered pairs.

### Stability when the retained quadric has missing labels

Suppose instead that \(P_0\subset P\) is retained and \(M=|P\setminus P_0|\le\delta q^2\), for a sufficiently small absolute \(\delta>0\). The same construction has
\[
 |U\setminus H|=O\bigl(q^{5/3}(M+q)^{1/6}\bigr).
\]
In particular, retaining a \(1-o(1)\) fraction of the quadric leaves no leading improvement over \(1/2\).

Each two-dimensional direction in \(H\) has a translate with at least \(|P_0|/q\) retained points by pigeonholing among its \(q\) affine translates. This suffices for transversality of \(H^\perp=\langle e\rangle\), the projection line cap, and the full-space cap of three labels per affine line. For the parallel-layer estimate, at most \(M\) secant cosets are lost from each full-quadric secant set \(P_d\). In the previous good-direction argument use the threshold \(|W_d|\ge C(M+q)\). Outside fewer than \(q/4\) shifts the full intersection has size at least half its mean by the same Fourier estimate, and for large enough \(C\) subtracting \(M\) still leaves sufficiently many secants to choose disjoint witnesses. The directional pair count guarantees more than \(2q^{3/2}\) good directions whenever the layer has more than \(C' q\sqrt{M+q}\) points. Thus we may take \(L=O(q\sqrt{M+q})\).

Call an occupied transverse line clean if its intercept is outside \(P\setminus P_0\). For a fixed clean intercept \(z\), project the missing points from \(z\) to the projective directions of \(H\). Each resulting direction has weight at most two by the cap property of \(P\), and the sum of weights is \(M\). The projective point-line incidence matrix has off-constant norm \(\sqrt q\). Thus the number of missing points in \(z+D\), over the two-dimensional directions \(D\subset H\), has mean at most \(M/q\) and squared deviation sum at most \(2qM\). For any small fixed \(\epsilon>0\), taking \(\delta<\epsilon/2\) gives only \(O(M/q)\) planes \(D\) with more than \(\epsilon q\) missing points in \(z+D\).

Take the heavy set \(S\) to consist of the nonzero slopes with at least 60 clean occupied lines. For each slope the majority argument can use its 30 clean intercepts. Away from \(O(1+M/q)\) exceptional planes, at most \(30\epsilon q\) directions suffer a loss of any selected secant, since a missing point distinct from an intercept can remove only the single direction from that intercept to the missing point. The majority bound has an absolute positive margin from the fraction \(1/2\), so a sufficiently small \(\epsilon\) preserves it. The disjoint-witness argument therefore bounds the number of ordered perpendicular slope pairs in \(S^2\) by \(O((1+M/q)|S|)\).

For a nonzero slope \(w'\), denote by \(g_{w'}\) the number of cross-layer pairs from occupied lines whose intercept is missing. Then \(\max g_{w'}\le3M\), and \(\sum_{w'}g_{w'}\le M m\), where \(m=|U\setminus H|\). The first bound counts at most three pairs per line. The second holds because the lines through a fixed missing intercept partition the outside labels and each carries at most three, so contributes at most \(m\) pairs. If \(m\) is more than a sufficiently large constant times \(L+M+q^{3/2}\), the same cross-layer pair count shows \(s=|S|=\Omega(m)\), after subtracting the pairs from the missing intercepts, the slope zero, and the slopes with at most 59 clean occupied lines.

Use the scalar partitions for \(w\in S\) as in the complete-quadric proof. The light clean slopes contribute \(O(q^2)\) pairs on average and the heavy clean slopes contribute \(O((1+M/q)m)\). For the pairs from missing intercepts use the fixed-nonzero-dot-product matrix on \(H\setminus\{0\}\). Its row sum is \(q^2\) and off-constant norm at most \(q\), as shown in the original slope bound. The average of \(g_{w'}\) over \(w\in S\) and \(w'\) perpendicular to \(w\) in the lifted sense is consequently at most
\[
 O(Mm/q)+\frac{q}{\sqrt s}\|g\|_2
 \le O(Mm/q+qM).
\]
The same-layer term remains \(O(mL/q+qm\sqrt{L/s})\). Combining all the terms and using \(s=\Omega(m)\) gives
\[
 m=O\bigl(L+M+q^{3/2}+q\sqrt M+q^{4/3}L^{1/3}\bigr)
   =O\bigl(q^{5/3}(M+q)^{1/6}\bigr).
\]
If \(m\) was too small to ensure \(s=\Omega(m)\), the same conclusion already follows from that threshold. The rank-three bound again controls the labels in \(H\).

## Fixed scalar layers of the cubic projective norm graph

For every sufficiently large prime power \(q\) and each \(c\in\mathbb F_q^*\), the graph on \(\mathbb F_{q^3}\) with \(xy\) an edge when \(x\ne y\) and \(N(x+y)=c\) contains \(J=K_{4,4}-e\). In characteristic two it contains \(K_{4,4}\). In particular, keeping an entire scalar layer of the cubic projective norm graph cannot supply a fifteen-edge-free construction, and a union of whole scalar layers cannot do so either.

For odd \(q\), take \(y\) with irreducible polynomial \(f(T)=T^3-uT^2+vT-a\) over \(\mathbb F_q\), with
\[
 uv=9a,\qquad 1+u+v=7a,\qquad a\ne0.
\]
Let \(y_1,y_2,y_3\) be its conjugates. All nine cross sums between two copies of this triple have norm \(8a\). The diagonal sums have norm \(N(2y_i)=8a\); the off-diagonal norms are all
\[
 (y_1+y_2)(y_1+y_3)(y_2+y_3)=uv-a=8a.
\]
Also each \(N(1+y_i)=1+u+v+a=8a\). Adjoin the scalar \(1\) on each side. All cross entries are now correct except possibly the scalar-to-scalar entry. Scale both sides by an element of norm \(c/(8a)\), which exists by norm surjectivity. Translating the rows by \(z\) and the columns by \(-z\) preserves their cross sums. Each possible equality of a row and a column forbids at most one \(z\). Thus the two sides can be made disjoint.

To find the odd-characteristic polynomial, for characteristic different from three take \(v=9(1+u)/(7u-9)\), \(a=u(1+u)/(7u-9)\). The polynomial after multiplying by \(7u-9\) is
\[
 (7u-9)T^3-u(7u-9)T^2+9(1+u)T-u(1+u).
\]
As a quadratic in \(u\) its discriminant is
\(49T^6-126T^5+207T^4+364T^3+63T^2+18T+1\), whose polynomial discriminant is \(2^{45}3^{12}7^3\). This is squarefree in characteristic different from two, three and seven. In characteristic seven the quadratic discriminant reduces to \(4T^4+4T+1\), which is nonsquare because a quadratic square with zero cubic term has zero linear term. In either case the quadratic has no content in the \(T\)-variable: the leading and constant coefficients are \(-7T^2-1\) and \(9T(1-T^2)\), which are coprime. Therefore the curve and its cubic over \(\overline{\mathbb F}_q(u)\) are irreducible. The discriminant in \(T\) of the multiplied polynomial is
\[
 -4(u-3)^2(u+1)(7u-9)(7u^2+12u+9)^2.
\]
This is geometrically nonsquare, including in characteristic seven, so the geometric Galois group is \(S_3\). In characteristic three take \(v=0\), \(a=1+u\). The cubic is geometrically irreducible by the degree-three separable rational map \(u=(T^3-1)/(T^2+1)\); its discriminant \(-4u^3(1+u)\) is geometrically nonsquare. In each case the splitting field is regular because its geometric and arithmetic groups both equal \(S_3\). Function-field Chebotarev gives an irreducible specialization for all sufficiently large \(q\). The ramification and genus are bounded uniformly by the degrees, and the finitely many excluded parameters \(7u=9\), \(a=0\) and the discriminant zeros can be omitted.

For characteristic two choose an irreducible \(f(T)=T^3+uT^2+(u+1)T+1\). The rational map \((T^3+T+1)/(T^2+T)\) on \(\mathbb P^1(\mathbb F_q)\) has three distinct preimages of infinity, so it misses at least two finite \(u\)'s. Such a \(u\) gives a cubic with no root. Let \(y_i\) be its conjugate roots. Take rows \(0,1+y_1,1+y_2,1+y_3\) and columns \(1,y_1,y_2,y_3\). The orbits of the triples are disjoint, since \(y_i+1=y_j\) would, by cycling conjugation of order three, imply \(1=0\). The mixed sums involving the scalars have norm one as do the diagonal \(1+y_i+y_i\) sums. For the other entries, \(1+y_i+y_j=1+u+y_k\) for the remaining conjugate \(y_k\), and \(N(1+u+y_k)=f(1+u)=1\). This gives \(K_{4,4}\) at norm one, and scaling realizes any nonzero \(c\).

The norm-one scalings and opposite translations act transitively on *ordered cross edges* of the norm-sum relation, including possible loops. In odd characteristic the fraction of translations making any chosen witness coincide across its two sides is \(O(q^{-3})\). Averaging the witness counts shows that a spanning \(J\)-free thinning must delete at least \((1-o(1))/15\) of the edges. In characteristic two translations coincide on the two sides and preserve distinctness, so the complete witnesses give a deletion fraction of at least \(1/8\), since each needs two deletions.

## Antipodal edges over the full tangent extension

Let \(q\) be sufficiently large and odd with \(-3\) a nonzero square in \(\mathbb F_q\). In the [tangent construction](#a-lower-bound-with-a-second-term-for-k_44-e), take \(s=1\), and take any \(q^2-q+1\) labels \(D\) of the prescribed form in \(W=\{(a,0,z)\}\). Then add \(x,-x\) as an edge for every \(x\in U_0\). The resulting graph remains \(J\)-free and on \(n=q^3\) vertices has
\[
 \tfrac12q^5+\tfrac12q^4-q^3+q^2-\tfrac12q-\tfrac12
\]
edges. For \(q=7\) a direct exhaustive triple check also gave \(9{,}306\) edges and no \(J\). The choice \(s=1\) is allowed because the roots of \(\xi^2+\xi+1=0\) are in \(\mathbb F_q\) and differ from \(\pm1\). As before \(D\) is independent.

An occurrence using at least two added edges has these edges as a matching with old cone endpoints. Orient the matching from rows \(x_i\) to columns \(-x_i\). For each two matching edges, at least one of the cross edges between them is present, so \(B(x_i,x_j)=-1\). If there are two matching edges, choose an unmatched full row \(x\) and an unmatched full column \(y\). All mutual pairings of \(x_1,x_2,x,-y\) are \(-1\). At most one of these vectors is from \(D\) up to sign, since \(x,y\) are adjacent and \(D\) is independent. If there are at least three matching edges, take three matched rows. If there are four matching edges, the fourth row completes a tuple of four. Otherwise an unmatched full row or full column completes it, negating the column. If both unmatched vertices are deficient, the missing edge is between them and the unmatched row still joins all matched columns, so it can be used. Again at most one of the four vectors has \(Q=-1\) instead of zero. The Gram determinant is \(-3\) if all four vectors are isotropic and \(1\) if one has \(Q=-1\), since its diagonal entry is then \(-2\). Both determinants are nonzero squares, impossible in the elliptic ambient form of nonsquare determinant.

An occurrence using just one added edge \(xy\), \(y=-x\), must have its missing edge incident to \(xy\). Otherwise it contains the matching deletion before adding \(xy\), which was ruled out by the bilinear four-cycle argument for the tangent construction. With no label from \(D\), the earlier scalar-fibre proof excludes \(J\). When \(D\) occurs it must be on one side, since a pair from \(D\) on opposite sides would be the missing edge and would be disjoint from \(xy\). Orient so that \(D\) occurs among the columns. If \(x\) is deficient, the other three rows are old cone vertices and all their edges to the four columns are old. Those rows are affinely independent, since an affine line not through zero contains at most two cone vertices and a common-neighbor relation of value one excludes a line through zero. Their dual affine line would contain \(y\) and all four columns. A line with four selected labels must be in \(W\), parallel to the axis \(u=(1,0,0)\), and cannot contain both an old cone vertex and an element of \(D\).

It remains to consider \(y\) deficient and \(x\) full. The three full columns in this case meet every row via old edges. They must be collinear on a line \(L\), since otherwise their dual is a line with four old cone vertices. The remaining full rows besides \(x\) would give two distinct \(r\) in the conic \(U_0\cap L^*\) with \(B(x,r)=-1\). Let \(d\in D\cap L\). If \(L\subset W\), the line cannot be parallel to \(u\), because that would give no old cone rows at all. Its three selected labels must be a cone vertex on \(\langle u\rangle\) and two points projecting to \(z,-z\) of norm one. The rows \(x,r\) have the same \(b\)-coordinate by adjacency to that cone vertex; adjacency to \(d\) gives \(\operatorname{Tr}((w_x-w_r)z^q)=0\). Consequently
\[
 B(x,r)=N(w_x-w_r)=N(k)=-k^2,\qquad w_x-w_r=zk,\quad k^q=-k.
\]
This cannot be \(-1\), for \(k^2=1\) would give \(k=\pm1\) of nonzero trace.

If \(L\) is outside \(W\), its other two selected points are old cone vertices \(p,q'\). Write \(d=t p+(1-t)q'\), where \(t\ne0,1\), and \(k=B(p,q')=-1/[t(1-t)]\). The points of \(U_0\cap L^*\) are \((p+q')/k+z\), with \(z\) in the anisotropic perpendicular plane and \(Q(z)=-1/k\). Identify the binary quadratic form with a scalar multiple of the field norm. If \(z_x\) is the perpendicular component of \(x\), the ratio \(\lambda=z/z_x\) has norm one and \(B(x,r)=2/k-\operatorname{Tr}(\lambda)/k\). The target value \(-1\) requires trace \(k+2\) and gives discriminant \(k(k+4)=k^2(2t-1)^2\). A norm-one element with this square discriminant must have a repeated root: if the two roots were distinct in the ground field, a root of norm one in that field would be \(\pm1\) and then its conjugate would be itself. Thus at most one such \(r\) exists. This finishes the avoidance proof. The edge count adds \(|U_0|/2=(q^3-q^2+q-1)/2\) to the tangent construction.

### Exact obstruction to other scalar-fibre edges

In the same tangent graph, adding a single edge \(xy\) with \(y=\alpha x\), \(\alpha\ne0,1,-1\), and \(x\notin\langle u\rangle\) creates \(J\). The two vertices each have \(q+1\) neighbors among the \(q(q+1)\) possible \(D\) labels, and these two neighborhoods are disjoint. The number of omitted labels is \(2q-1\), so orient the edge so that \(x\) has a selected neighbor \(d\in D\). An isometry takes \(x\) to \((1,0,0)\). Then \(d=(a,1,z)\) and \(Q(d)=-1\), so an isometry fixing \(x\) takes \(d\) to \((-1,1,0)\) via the coordinate shift in the original scalar-fibre proof.

For \(t\in\mathbb F_q\setminus\{0,1\}\) choose \(v\in\mathbb F_{q^2}\) with \(N(v)=-1/[t(1-t)]\). The cone points with \(b=1\) and last coordinates \((1-t)v,-tv\) give \(p,q'\) with \(d=t p+(1-t)q'\) and \(k=B(p,q')=-1/[t(1-t)]\). As above the conic of old common neighbors of \(p,q'\) contains \(x\). For \(r\) in this conic the condition \(B(y,r)=1\) now gives norm one and trace \(2-k/\alpha\) for the perpendicular ratio. Its discriminant is \(k^2\alpha^{-2}\bigl(1+4\alpha t(1-t)\bigr)\). The quadratic in parentheses has distinct roots over the algebraic closure because \(\alpha\ne-1,0\), so for large \(q\) some \(t\ne0,1\) makes it nonsquare, by the quadratic character count. Both roots are then in \(\mathbb F_{q^2}\) and have norm one, giving the two required rows other than \(x\). A fourth row from the conic may be chosen to miss \(y\). These rows are distinct from the columns \(p,q',d,y\): the old isotropic \(p,q'\) have no loops, \(d\) is outside the cone, and \(y\) does not pair to one with \(p,q'\). Adding \(xy\) gives the required copy.

## Arbitrary extra edges on the complete elliptic cone

Over odd fields, a \(J=K_{4,4}-e\)-free supergraph of the complete old elliptic cone has at most \(O(q^4)\) extra edges on its old labels, even with arbitrary extra adjacencies. This does not compare the unrestricted Turán numbers.

Let \(A\) be the old pairing-one adjacency and \(H\) the adjacency of the extra edges, with \(h\) edges. Discard the \(O(q^4)\) possible extra edges within scalar fibres. Thus an orientation \(xy\) of an extra edge has \(s=B(x,y)\ne0,1\). The cone has order \(N_0=\Theta(q^3)\), is \(q^2\)-regular, and \(A=\alpha\mathbf1\mathbf1^{\mathsf T}+E\) with \(\alpha=q^2/N_0\) and \(\|E\|\le q\). Write \(d\) for the degree vector of \(H\). Every vertex of the supergraph has degree \(O(q^2)\). For its neighborhood \(S\), any pair of other old labels has at most three common old neighbors in \(S\), since four would give \(K_{3,4}\) with the original vertex. Counting those pairs through the labels of \(S\) gives \(|S|\binom{q^2-1}{2}\le3\binom{N_0-1}{2}\). Hence \(\sum d(x)^2=O(q^2 h)\). Therefore the number of ordered alternating four-cycles is
\[
 \operatorname{tr}((AH)^2)
 =\alpha^2(2h)^2+2\alpha d^{\mathsf T}Ed+\operatorname{tr}((EH)^2)
 \ \ge\ c_0 h^2/q^2-O(q^2h).
 \tag{AC.1}
\]
The last error uses \(\|EH\|_{\mathrm F}^2\le q^2\|H\|_{\mathrm F}^2\). All four labels of an alternating walk counted here are distinct because the old and extra edges are disjoint and loopless.

Orient an alternating quadrangle with extra edges \(xy,zw\) and old edges \(xw,zy\). Cases in which \(x,z\) or \(y,w\) are proportional cost \(O(q^2h)\): for fixed \(xy\), proportionality fixes the other label of that pair from its old pairing-one requirement, leaving at most \(q^2\) choices for the last label. We now show that, for each \(xy\), all but \(O(q^2)\) of the remaining choices of \(z,w\) satisfying the old cross edges and \(B(z,w)\ne1\) supply a three-edge path between the old common neighborhoods
\[
 C=N_A(x)\cap N_A(z),\qquad D=N_A(y)\cap N_A(w).
\]

Put \(a=B(x,z)\ne0\), \(b=B(y,w)\ne0\), and \(t=B(z,w)\ne1\). The common neighborhood \(C\) is the affine conic with center \(p_0=(x+z)/a\) and with level \(-1/a\) in the anisotropic perpendicular plane to \(\langle x,z\rangle\). Likewise \(D\) has center \((y+w)/b\) and level \(-1/b\) in the perpendicular plane to \(\langle y,w\rangle\). For \(p\in C\), put \(u=B(p,y)\) and \(v=B(p,w)\). Its degree into \(D\) is at most two. In fact its perpendicular projection to the anisotropic plane for \(D\) has nonzero norm \(-uv/b\): a null old vector perpendicular to \(y\) or \(w\) would be proportional to that vector, and proportionality is incompatible with \(p\in C\) by \(s,t\ne1\). The binary line-section discriminant, after multiplying by \(b^2\), is
\[
 F(p)=(b-u-v)^2-4uv.
\]
The degree is two when \(F(p)\) is a nonsquare and one when it is zero. This follows by solving the pairing equation in the anisotropic plane with norm level \(-1/b\); the anisotropic binary form changes the square class of the usual discriminant by a nonsquare.

We determine when \(F\) can be a square in the function field of \(C\) over \(\mathbb F_q\), including the possibility that it is zero. The affine conic has two conjugate points at infinity. The functions \(u,v\) are nonconstant affine-linear functions of \(p\) with simple poles at both points. Indeed \(y,w\) do not lie in \(\langle x,z\rangle\): the only null directions there are those of \(x,z\), ruled out by the extra-edge and old-cross requirements. Their perpendicular projections are therefore nonzero and an \(\mathbb F_q\)-linear functional on the anisotropic plane cannot vanish at just one of its conjugate directions at infinity. Both \(u\) and \(v\) have no rational zero on \(C\), as noted above, so each has one conjugate pair of distinct zeros.

If \(F=\Delta^2\), the two functions \(b-u-v\pm\Delta\) have at most a simple pole at each point at infinity and product \(4uv\). Each must have two zeros, so they are proportional to \(u\) and \(v\), one to each, even when the two zero divisors coincide. Write the factors as \(\alpha_1 u,\alpha_2 v\) with \(\alpha_1\alpha_2=4\). It follows that
\[
 2b=(2+\alpha_1)u+(2+\alpha_2)v.
\]
In particular \(v=\gamma u+d_0\) with \(\gamma\ne0\), and substitution gives \(b=d_0(1-1/\gamma)\). Neither coefficient \(2+\alpha_i\) can vanish, since that would make both vanish and \(b=0\).

For fixed \(xy\), choose hyperbolic coordinates \(Q(a_0,b_0,Z)=a_0b_0+\mathrm N(Z)\) with \(x=(1,0,0)\), \(y=(0,s,0)\). Write
\[
 z=(1/s,-s\mathrm N(Z),Z),\qquad w=(-\mathrm N(W),1,W),
\]
as required by the old cross edges. For a fixed \(z\) with \(a=-s\mathrm N(Z)\ne0\), the dependence \(v=\gamma u+d_0\) says that the projections of \(w,y\) to \(\langle x,z\rangle^\perp\) are proportional by \(\gamma\). Their last coordinates are \(W-Z/a\) and \(-s Z/a\), respectively, so \(W=\kappa Z\) with \(\kappa=(1-s\gamma)/a\). Then \(b=a\kappa^2\), \(t=s\gamma^2\), and evaluation at the conic center gives
\[
 d_0=\frac{1+t-\gamma(s+1)}a=\kappa(1-\gamma).
\]
The square condition \(b=d_0(1-1/\gamma)\), with \(\kappa\ne0\), yields \((1-s)\gamma^2-\gamma+1=0\). There are at most two such \(w\) per \(z\), and hence \(O(q^2)\) choices per fixed \(xy\). Also \(F\) cannot be identically zero: then the two factors would be the same, so \(u,v\) would have the same zero divisor and be proportional, contrary to the relation with nonzero constant term \(2b\).

For all other choices, the one-variable quadratic-character bound on the rational conic gives \(\Omega(q)\) points \(p\) of degree two into \(D\). If \(F\) is a nonsquare constant times a function square, the same assertion holds directly off its bounded set of zeros and poles. The degree-one vertices on either side number \(O(1)\), since the symmetric discriminant is also nonzero as a function and has bounded degree. The two conics share at most two labels. Indeed their affine planes are distinct since their hyperbolic spans are distinct, and their intersection is at most an affine line avoiding zero, with at most two cone labels. The spans cannot coincide because \(y\notin\langle x,z\rangle\). Remove the shared labels. There are still edges with degree two at both endpoints, giving a three-edge path, by the maximum degree two and the \(O(1)\) endpoints of degree one. The conics contain none of the four anchor labels, as follows from looplessness in their definitions and \(s,t\ne1\).

Such a path on two points of \(C\) and two of \(D\), together with the anchors, gives \(J\): the anchors supply all four cross entries in their two-by-two block, each conic supplies the edges to its defining anchor pair, and the path supplies three entries of the last block. If \(h\) exceeds a sufficiently large multiple of \(q^4\), (AC.1) exceeds the aggregate \(O(q^2h)\) exclusions. Hence at least one such \(J\) exists, proving the stated bound.

## A bound for arbitrary fully retained projective directions

Let \(S\subseteq\operatorname{PG}(3,q)\), take every nonzero vector over each direction in \(S\), and join distinct vectors at \(B=1\) for any nondegenerate symmetric bilinear form \(B\). If the graph avoids \(J=K_{4,4}-e\), then \(|S|\le q^2+O(q)\) uniformly over the form and over \(S\). Hence its edge coefficient at order \(((q-1)|S|)^{5/3}\) is at most \(1/2+O(1/q)\). This applies to arbitrary selections of directions with complete scalar fibres and all pairing-one edges.

Use the polarity \(P\mapsto P^\perp\) of \(B\). If a projective line \(P\) contains four selected directions and \(d\in P\) is a different direction, take an affine line parallel to \(d\) in its two-dimensional vector space, avoiding zero. Its four representatives have one common neighbor in each direction in
\[
 S\cap d^\perp\setminus P^\perp.
\]
Thus four such directions give \(K_{4,4}\). In this argument and the one below, the row representatives and column representatives can be multiplied by reciprocal global scalars to avoid overlap of their physical labels. Each pair of labels sharing a projective direction excludes at most two scalars, so a choice exists for sufficiently large \(q\).

As \(d\) runs over \(P\), the planes \(d^\perp\) partition outside the line \(P^\perp\). If \(P\) has at least five selected directions, any \(d\) can be used with four other directions, so the \(K_{4,4}\) obstruction bounds \(|S|\le |S\cap P^\perp|+3(q+1)\le4(q+1)\). We may therefore assume every line has at most four selected directions. For a line \(P\) with exactly four, all but at most \(3(q+1)\) members of \(S\) lie in the union of the four planes \(d^\perp\) for \(d\in S\cap P\). If two distinct lines have exactly four selected directions, their two unions share at most one plane. Intersections of two different planes are lines, so \(|S|\le q^2+O(q)\) in that case. In the remaining case there is at most one four-secant.

Let \(\mathcal L\) be the lines with exactly three selected directions, and put \(t=|\mathcal L|\). Counting other selected directions along the \(q^2+q+1\) lines through each \(x\in S\) gives
\[
 3t\ \ge\ |S|(|S|-q^2-q-2)-8.
\]
Suppose that \(|S|\ge q^2+Cq\) for a sufficiently large absolute \(C\), so \(t\) is at least a large constant times \(q^3\). Write \(r(x)\) and \(s(x)\) for the numbers of lines through projective point \(x\) in \(\mathcal L\) and in \(\{Q^\perp:Q\in\mathcal L\}\), respectively. Both have mean \(\mu=(q+1)t/(q^3+q^2+q+1)\). The point-line incidence matrix has squared off-constant singular value \(q^2+q\), since two different points lie on just one common line. Thus
\[
 \sum_x (r(x)-\mu)^2,\ \sum_x(s(x)-\mu)^2=O(q^2t),
 \qquad
 \sum_x r(x)s(x)\ge (1+o(1))t^2/q-O(q^2t).
\]
This counts ordered \(P,Q\in\mathcal L\) with an intersection of \(P\) and \(Q^\perp\), weighted by the intersection size. Pairs \(P=Q^\perp\) contribute only \(O(qt)\).

Let \(\mathcal B=\{d:|S\cap d^\perp|\le7\}\). Point-plane incidence has off-constant singular value \(q\), since different planes meet in a line. With \(|S|\ge q^2\), the mean plane occupancy is at least a constant times \(q\), and this variance bound gives \(|\mathcal B|=O(q^2)\). The contribution to \(\sum r(x)s(x)\) for \(x\in\mathcal B\) is \(O(t^2/q^2+q^2t)\), by the same point-line variance bound and Cauchy's inequality on \(\mathcal B\). The pairs whose intersection belongs to \(S\cap P\) contribute at most \(3(q^2+q+1)t\). Applying these exclusions symmetrically to \(Q\cap P^\perp\) costs the same orders of magnitude. For a large enough constant \(C\), we can therefore choose \(P,Q\) meeting each other's polar lines in single directions \(d=P\cap Q^\perp\) and \(e=Q\cap P^\perp\), neither selected nor in \(\mathcal B\).

The restriction of \(B\) between the two vector planes has rank one, with kernels \(d,e\). Choose affine lines in these planes, parallel to \(d,e\), on which the pairing is constantly one. There are three selected directions on each, supplying a complete three-by-three block. The old common neighbors of the three columns have one representative in each selected direction in \(e^\perp\setminus Q^\perp\), and the common neighbors of the three rows have one in each selected direction in \(d^\perp\setminus P^\perp\). Each set contains at least four directions, because \(d,e\notin\mathcal B\) and a projective line contains at most four selected directions. Choose a fourth row and a fourth column and apply the reciprocal scaling to separate the labels. This gives \(J\).

Finally, each vertex has at most \(|S|\) neighbors and the order is \(N=(q-1)|S|\). The coefficient bound is \(\tfrac12(|S|/(q-1)^2)^{1/3}\le1/2+O(1/q)\), as claimed.

## Affine-line mixing for four-dimensional pairing graphs

There are absolute constants \(C,c>0\) with the following property. Let \(Cq^{-1/6}\le\epsilon\le1\), let \(X\subseteq\mathbb F_q^4\setminus\{0\}\) have \(|X|\ge(1+\epsilon)q^3\), and join distinct vectors at \(B=1\) for any nondegenerate symmetric bilinear form \(B\). The graph contains \(J=K_{4,4}-e\) even after arbitrary deletion of at most \(c\epsilon^4 q^4\) pairing edges. In particular a \(J\)-free full pairing graph has \(|X|\le q^3+O(q^{17/6})\), and at order \(N=\Theta(q^3)\) its leading edge coefficient is at most \(1/2\). There is no restriction on the number of selected vectors along a line.

### The graph of reciprocal affine lines

Take all affine lines \(L=a+\langle d\rangle\) avoiding zero as vertices of an auxiliary graph. Put
\[
 L^*=\{w:B(a,w)=1,\ B(d,w)=0\}.
\]
This is an affine plane avoiding zero. Connect \(L,M\) when \(M\subset L^*\).

This is a symmetric relation; allow a loop at \(L\subset L^*\) for the auxiliary zero-one adjacency matrix \(A\). The number of lines is \(v=\Theta(q^6)\), and the row sum is \(D=q(q+1)\), the number of affine lines in a plane.

Let \(P,R,E\) be three incidence matrices with columns indexed by the off-origin lines. Their rows are indexed, respectively, by nonzero points, projective directions, and two-dimensional linear subspaces. A column of \(P\) indicates the points on the line. A column of \(R\) indicates its direction. A column of \(E\) indicates its linear span with the origin. Then
\[
 A^2=q^2 I+P^{\mathsf T}P+R^{\mathsf T}R-E^{\mathsf T}E.
\]
For two distinct lines, a common reciprocal line exists precisely when their affine span is an affine plane avoiding zero, and then that common line is unique. The first two terms with incidence matrices indicate intersecting and parallel lines, respectively. The last subtracts the coplanar pairs whose common affine plane contains zero. On the diagonal, the incidence terms contribute \(q+1-1=q\), giving the row degree \(D\) as required.

The row Gram matrix \(PP^{\mathsf T}\) counts off-origin lines through pairs of nonzero points. It equals \((q^3+q^2+q)I+\mathbf1\mathbf1^{\mathsf T}-P_0\), with \(P_0\) the block matrix of ones on scalar fibres: two different nonproportional points determine one such line, whereas proportional points determine none. Since \(P\) has constant row and column sums, this bounds the norm of \(P^{\mathsf T}P\) on the orthogonal complement of the constants by \(q^3+q^2+q\). Also \(R^{\mathsf T}R\) has norm \(q^3-1\), and the \(E^{\mathsf T}E\) term is subtracted and positive semidefinite. It follows that
\[
 \|A|_{\mathbf1^\perp}\|=O(q^{3/2}).
 \tag{AL.1}
\]

### Reducing the line count to supersaturation

The full pairing-one matrix on the nonzero vectors is \(q^3\)-regular and has off-constant singular values at most \(q^{3/2}\). Its square counts common neighbors, namely \(q^3\) on diagonal, zero for distinct proportional vectors, and \(q^2\) for independent pairs. Equivalently it is \(q^3 I+q^2\mathbf1\mathbf1^{\mathsf T}-q^2 P_0\), with \(P_0\) the block matrix of ones on scalar fibres. Hence in the full graph
\[
 e(X)=\frac{q^3|X|^2}{2(q^4-1)}+O(q^{3/2}|X|),
\]
absorbing removal of possible loops into the error.

In a supposed \(J\)-free counterexample, restrict to \(\lceil(1+\epsilon)q^3\rceil\) labels. Fix a small absolute \(\lambda>0\), and remove the labels incident with more than \(k=\lambda\epsilon^3q\) deleted edges. This removes at most \((2c/\lambda)\epsilon q^3\) labels, so \(c\) sufficiently small leaves order \(N\ge(1+\epsilon/2)q^3\). The \(O(c\epsilon^4 q^4)\) deletions and the spectral error in the full pairing count give at least \((1/2+c_0\epsilon)N^{5/3}\) surviving edges for an absolute \(c_0>0\), since \(\epsilon\ge Cq^{-1/6}\). Prune at degree \(\delta q^2\), for a small absolute \(\delta>0\). The same coefficient lower bound holds for the remaining normalized size, by \(N^{5/3}-n^{5/3}\ge N^{2/3}(N-n)\) for \(n\le N\). The \(K_{3,4}\) upper bound and the absolute remaining edge count give \(|Y|=\Omega(N)\) for the remaining label set \(Y\). This graph has minimum degree at least \(\delta q^2\) and losses at most \(k\) per label. The unrestricted \(K_{3,3}\) supersaturation inequality (Q.1) gives at least \(c_2\epsilon^3q^9\) copies of \(K_{3,3}\) for an absolute \(c_2>0\): the surplus of the left-hand side over the leading term on the right is \(\Omega(\epsilon |Y|^{7/3})\), and the cubic-root term accounts for it.

For each affine line \(L\) avoiding zero write \(s_L=|Y\cap L|\), \(t_L=|Y\cap L^*|\), counting geometric incidences even if an edge is deleted. Each actual \(K_{3,3}\) has a collinear triple on at least one side. Three linearly independent rows constrain common neighbors to an affine line, while three linearly dependent rows with a common neighbor form an affinely collinear triple, by evaluating their dependence at that neighbor. In either case the line avoids zero. Count these copies using the geometric rectangles \(Y\cap L,\ Y\cap L^*\), with the actual surviving edges.

### High occupancy and variance estimates

In a \(J\)-free graph every such rectangle contains at most \(4\bigl(\binom{s_L}{3}+\binom{t_L}{3}\bigr)\) copies of \(K_{3,3}\). In any copy, if both triples have at least five witnesses on their opposite sides, two extra witnesses can be chosen distinct from each other and from the original six, giving \(J\). This remains valid when the two rectangle label sets overlap: a witness adjacent to a triple cannot equal one of its labels in a loopless graph, and the two extra witnesses each have at least two choices after excluding the original six. Hence at least one triple has at most four witnesses and accounts for at most four copies.

If \(s_L\ge4\) then \(t_L\le4k+7\): otherwise four points of \(Y\cap L\) lose at most \(4k\) of the opposite points to edge deletions and at most four to label overlap, leaving a \(K_{4,4}\). Also \(\sum_L\binom{s_L}{3}=O(q|Y|^2)=O(q^7)\) by unique lines through pairs. Thus the contribution of \(s_L\ge4\) rectangles to the \(K_{3,3}\) count is \(O(q^7+\lambda^3\epsilon^9q^9)\), using that there are \(O(q^6)\) affine lines.

For \(s_L=3\), we claim the uniform cap
\[
 t_L=O_\delta(q^{3/2}+qk).
 \tag{AL.2}
\]
To prove it, remove the three row labels and their broken incidences from \(Y\cap L^*\), yielding a set \(W\) adjacent to all three, with \(w=|W|\ge t_L-3k-3\). For a vertex \(x\notin L\), its pairing-one hyperplane meets \(L^*\) in a line \(M\) or is disjoint, by double duality. The number of surviving neighbors of \(x\) in \(W\) is at most three, or there is a \(K_{4,4}\). Hence a line \(M\) arising this way has \(|W\cap M|\le k+4\), counting the possible loop and the deleted edges. For fixed \(M\), there are at most \(q^2\) choices of \(x\in M^*\). The line occupancies of \(W\) in its affine plane have mean \(w/q\) and variance sum \(qw-w^2/q\le qw\) by counting pairs of points on their unique line. For \(w\ge2q(k+4)\), there are only \(O(q^3/w)\) lines with at most \(k+4\) points of \(W\). Their total surviving incidences from \(W\) to vertices outside \(L\) are at most \(O(q^5/w)\). The minimum-degree lower bound is \((\delta q^2-q)w\), allowing all \(q\) labels on \(L\) as neighbors. This yields \(w=O_\delta(q^{3/2})\) in that range, and proves (AL.2) in either case.

Across all affine lines the dual count has variance
\[
 \sum_L(t_L-\mu)^2=O(q^7),\qquad \mu=O(q).
 \tag{AL.3}
\]
Indeed, let \(b_d=|Y\cap d^\perp|\) and let \(\bar b\) be its mean over projective directions. The \(q^3\) linear forms on \(d^\perp\) have average occupancy \(b_d/q\) at value one. The tests at two independent nonzero \(w\)'s are independent and those at distinct proportional \(w\)'s have nonpositive covariance. The variance sum is therefore at most \(q^2 b_d\), which bounds \(\sum_{L\parallel d}(t_L-b_d/q)^2\) by the parametrization of the nonzero forms. Summing this uses \(\sum_d b_d=(q^2+q+1)|Y|=O(q^5)\). The point-plane matrix in projective space has off-constant singular value \(q\), since planes intersect in lines, and the scalar-fibre weights have squared sum at most \(q|Y|\). Thus \(\sum_d(b_d-\bar b)^2=O(q^3|Y|)=O(q^6)\). Multiplying by \(O(q^3)\) lines per direction and \(1/q^2\) accounts for the shift from \(b_d/q\) to \(\mu=\bar b/q\) in (AL.3).

### Finding a surviving reciprocal pair

For \(s_L=3\), the lines with \(t_L>C_1q\) for a sufficiently large fixed \(C_1\) contribute only
\[
 O_\delta\!\left((q^{3/2}+qk)\sum_L(t_L-\mu)^2\right)
 =O_\delta(q^{17/2}+\lambda\epsilon^3q^9)
\]
copies, using \(t_L-\mu\ge t_L/2\), (AL.2), and the elementary bound \(\binom{t_L}{3}\) for the number of column triples. Those with \(t_L<3k+12\) contribute \(O(\lambda^3\epsilon^9q^9+q^6)\) copies. Choose \(\lambda\) sufficiently small and \(C\) sufficiently large to absorb these contributions and the \(s_L\ge4\) contribution into a small fraction of the supersaturation lower bound. Thus \(\Omega(\epsilon^3q^6)\) lines have \(s_L=3\) and \(3k+12\le t_L\le C_1q\), since each accounts for only \(O(q^3)\) copies. Discard the at most \(O(q^5)\) lines satisfying \(L\subset L^*\), using \(B(a,d)=B(d,d)=0\) to bound them by \(q^2\) offsets per direction.

For a remaining family of size \(h\ge c_3\epsilon^3q^6\), (AL.1) counts at least \(Dh^2/v-O(q^{3/2}h)=\Omega(h^2/q^4)\) ordered reciprocal pairs, since \(\epsilon\ge Cq^{-1/6}\) with large \(C\). At most \(O(qh)\) pairs meet as affine lines: for \(L\not\subset L^*\) a reciprocal \(M\) meeting \(L\) must pass through the unique possible intersection point, with at most \(q+1\) choices. A fixed deleted pairing edge \(xy\) spoils only \(O(q^3)\) pairs in which it joins the two line triples. If \(x\in L,\ y\in M\), then \(L\) goes through \(x\) in a direction in \(y^\perp\), at most \(q^2+q+1\) choices, and \(M\) is a line through \(y\) in \(L^*\), at most \(q+1\) choices. The spoiled count is \(O(c\epsilon^4q^7)\), which is \(o(h^2/q^4)\) because \(\epsilon^2q\to\infty\). The meeting pairs similarly cost \(o(h^2/q^4)\). Thus a disjoint reciprocal pair has its complete three-by-three block intact. For each extra vertex choose a point in the appropriate dual plane that sees all three opposite line labels. Each choice excludes at most \(3k\) deleted incidences and at most seven already selected labels, while the dual occupancy is at least \(3k+12\). These eight labels give \(J\) regardless of the edge between the two extra vertices.

## Two complete elliptic cones with a separate cross pairing

Take two disjoint types, each indexed by all the nonzero vectors over the directions of an elliptic quadric in its own four-dimensional space over \(\mathbb F_q\). Within the first type use a nondegenerate symmetric bilinear relation at a fixed nonzero value, and for edges between the types use any nondegenerate bilinear pairing at a nonzero value. The graph contains \(K_{4,4}\) for large \(q\), regardless of the edges within the second type.

Use the first type's pairing to identify the second space with the first via an invertible linear map, and absorb the two fixed nonzero values by scaling column representatives. This gives two projective elliptic quadrics \(Q_0,Q_1\) in the same space, and old rows are adjacent to all selected columns exactly when they pair to one with all the normalized column vectors. For \(i=0,1\) there are \(q^2+1\) points of \(Q_i\). Through every exterior point there are \(q+1\) tangent lines to \(Q_0\), by its polar plane section, so at least \((q^2-q)/2\) secants to \(Q_0\). A point on \(Q_0\) lies on \(q^2\) secants. Counting incidences with the points of \(Q_1\) gives at least \((q^2+1)(q^2-q)/2\). Only \(O(q^3)\) of those incidences can come from lines tangent to \(Q_1\), because each tangent is counted once. Thus some projective line is secant to both quadrics.

In the corresponding two-dimensional vector space, choose a direction \(d\) distinct from the at most four selected column directions and such that \(d^\perp\) is nontangent to \(Q_0\) under the first type's pairing. At most two directions on the projective line have tangent polar plane, since such directions lie on its inverse image of the dual elliptic quadric. Choose an affine line of direction \(d\) avoiding zero inside the two-dimensional space. The four column directions have unique representatives on it, two in each type. The plane \(d^\perp\) contains \(q+1\) directions of \(Q_0\). At most two of these pair to zero with the entire two-dimensional column space. Every other direction contains a unique row vector pairing to one with the affine line, so four rows can be chosen distinct from the two first-type columns. This yields \(K_{4,4}\) as claimed.

## Both decorations in the tangent construction

In the antipodal tangent construction, partition \(D\) by its last coordinate \(z\). Inside each resulting vertical fibre add any \(J\)-free graph. The combined construction still avoids \(J\). In particular, choose \(q-1\) full fibres of size \(q\) and one singleton in \(D\). At \(n=q^3\) the preceding lower bound increases by \((q-1)\operatorname{ex}(q;J)\), which is at least \((1/2-o(1))q^{8/3}\). The [exhaustive \(q=7\) check](scripts/check_tangent_decorations.py) with full cliques on the six size-seven fibres gave 9,432 edges and no \(J\).

Outside any old scalar fibre or new vertical fibre, each vertex has at most one neighbor in that fibre. Two vertices in the same fibre also have no common neighbor outside it. Thus a copy of \(J\) either stays in one fibre or has at most one row and one column from each, since two same-fibre rows would draw at least three common columns from the fibre and force every row and column into it. In a copy spanning fibres the added edges are a matching. At most one of them is a vertical edge in \(D\), since two vertical matches in distinct fibres would make both cross edges absent.

If the sole addition used is a vertical edge \(dy\), one of its endpoints is deficient because the base graph avoids the matching deletion. Orient that endpoint as the row. The other three rows are old cone vertices since they all meet the full column \(y\in D\) and no other vertical addition is used. They are affinely independent and their dual affine line cannot contain four columns including \(y\) and have old cone neighbors, by the original tangent argument. If there are no vertical additions, avoidance follows from the antipodal proof.

Finally suppose a vertical match \(d,y=d+\tau u\) coexists with an old antipodal match \(x,-x\). At least one of \(xy,d(-x)\) is present. If \(xy\) is present, there is at most one old cone vertex adjacent to both \(-x\) and \(y\). Indeed an isometry fixing the axis puts \(x=(0,b,0)\), \(b\ne0\), and \(y=(1/b,0,z_0)\) with \(N(z_0)=1\). An old common neighbor then has \(a=-1/b\), \(b_{\rm neighbor}=-bN(z)\), and the second pairing gives \(N(z+z_0)=0\). Hence \(z=-z_0\) determines the only candidate. No other row from \(D\) can be adjacent to \(y\), since an occurrence spanning fibres cannot use another row from the vertical fibre of \(d\). If \(d(-x)\) is present, the same argument with the sides reversed gives at most one other column adjacent to both matched rows. When both edges are present, at least one side needs two such common neighbors because only one edge may be missing. When only one is present, the missing edge is already used and the corresponding side needs two. Both cases are impossible.

## A lower bound for the balanced domino links

The asymptotic balanced link envelope cannot have intercept \(1\). For parts of size \(h\) there are domino-free bipartite graphs with
\[
 e\ge\left(\frac{47}{42}\sqrt{\frac67}-o(1)\right)h^{3/2}
 =(1.0360367\ldots-o(1))h^{3/2}.
\]
Start from the incidence graph of points and lines of a projective plane of order tending to infinity, with \(N\) vertices in each part and \((1+o(1))N^{3/2}\) edges. Duplicate a fraction \(p=1/6+o(1)\) of vertices of each part. Edges with exactly one duplicated endpoint become a two-edge star. With two duplicated endpoints replace the block by a perfect matching; with neither keep the edge. Choosing the two duplicate sets uniformly and independently at fixed sizes, the expected physical edge count is \((1+2p-p^2+o(1))N^{3/2}\), so some choice achieves this and has \(h=(1+p)N\).

Every four-cycle projects to a closed walk with a repeated vertex on at least one side, since the base has no four-cycles. It uses the two clones of one base vertex and two unduplicated neighbors of that vertex. In fact a doubled-doubled matching block cannot be used in a cycle with such a repetition. Consequently any two four-cycles sharing a physical edge use the same pair of clones and cannot form a domino. This gives the stated coefficient. In the normalization of the spectral upper proof it gives \(M\ge1.0360367\ldots\) at \(z=0\). An argument using only the maximum edge count of one balanced domino-free link cannot reach Brown's \(1/2\) coefficient by that summation.

## Spectral bound for variable-radius extensions

In the [variable-radius extension of a quadratic distance graph](#variable-radius-extensions-of-quadratic-distance-graphs), the number of added vertices is \(O(q^2)\) if \(J\) is avoided. Keep the notation \(s\ne0\) for the old radius and \(r_x\) for the new label \(x\). As before the class \(r_x=s\) has size \(O(q^2)\), so restrict to the remaining \(M\) labels and write \(a=r_x-s,\ b=r_y-s,\ w=Q(y-x)\). The previous discriminant is
\[
 D_{r_x}(w,r_y)=(w-a-b)^2-4ab.
\]

Introduce the five-dimensional quadratic cone \(Q(v)-N(z)=0\) on \(\mathbb F_q^3\times\mathbb F_{q^2}\), where \(N\) is the binary anisotropic norm. Its additive convolution matrix has degree \(q^4\) and off-constant norm at most \(q^2\). For completeness, expand the indicator of the equation using a nontrivial additive character \(\psi\) of \(\mathbb F_q\). At a nonzero frequency the zero multiplier contributes zero, and the quadratic Gauss sum for multiplier \(t\ne0\) is a fixed scalar of magnitude \(q^{5/2}\) times \(\chi(t)\psi(-D/t)\), with \(D\) given by completing the square. Summing over \(t\ne0\) after division by \(q\) gives magnitude at most \(q^2\), since substitution \(t\mapsto t^{-1}\) gives an ordinary Gauss sum or zero. At the constant frequency the zero multiplier contributes \(q^4\) and the other terms cancel.

Lift each new label \((x,a)\) to all \((x,z)\) with \(N(z)=a\). Each layer has \(q+1\) points because \(a\ne0\). For fixed \(u\) of norm \(a\), the number of points \(z\) with \(N(z)=b\) and \(N(z-u)=w\) is
\[
 1-\chi\big((w-a-b)^2-4ab\big).
\]
Indeed the ratio \(z/u\) must have norm \(b/a\) and trace \((a+b-w)/a\). A nonsquare discriminant gives two conjugate roots, zero gives one, and a nonzero square gives no element with the specified conjugate pair. Consequently the cone incidence sum on the lifted set, divided by \(q+1\), is the sum of \(1-\chi(D_{r_x}(w,r_y))\) on the selected labels. The spectral estimate gives
\[
 \sum_{x,y}\chi(D_{r_x}(Q(y-x),r_y))=-M^2/q+O(Mq^2).
\]

The earlier coordinate-pair calculation bounds the number of ordered pairs with \(R=0\) and \(w\ne0\) by \(O(Mq^{3/2}+M^{3/2}q)\), and the same bound applies to \(D_{r_x}=0\). To recall the count, each fixed-center polynomial condition holds on \(O(q^3)\) of the \(q^4\) columns \((y,r_y)\), and two such rows share \(O(q^2)\) columns since they impose two quadratic equations in the squared distances and radius. Cauchy–Schwarz on the \(M\) selected columns gives the bound. Pairs with \(w=0\) contribute \(O(Mq^2)\). If \(M/q^2\) is arbitrarily large, these exceptional pairs are \(o(M^2)\) while the signed sum is \(o(M^2)\). There must be an eligible pair with positive sign, which gives \(K_{4,4}\) by the two-sphere certificate. This proves the \(O(q^2)\) bound.

## A projective arc variant of the tangent construction

Keep the old elliptic cone and its pairing-one graph. Let \(S\) be a set of directions in the tangent plane \(W=u^\perp\) containing \(u\), with at most three directions on every projective line. Adjoin all \(q-1\) nonzero scalar representatives of each direction in \(S\setminus\{u\}\). Keep all pairing-one cross edges and make the new vertices independent. The graph is \(J\)-free. A line outside \(W\) avoiding the origin contains at most two old labels and one new label. A line in \(W\) avoiding the origin contains at most three selected labels, since it meets each scalar direction at most once and its projective closure is a line. In a \(J\) copy, one of the central triples must be collinear by the four-dimensional duality calculation. It contains a new vertex, so the opposite full triple consists of old vertices and is affinely independent. Its dual line must then contain four of the selected labels, impossible.

Each new direction contributes \(q-1\) vertices of cross degree \(q^2-q\), just as in the full tangent construction. For a concrete choice take \(q=3^{2m}\) with \(m\) odd and use the projective points of the smooth cubic \(Y^2Z=X^3-XZ^2\), moving its point at infinity to \(u\). No line contains four of its points. It has four points over \(\mathbb F_3\), hence the Frobenius polynomial is \(T^2+3\). The [elliptic curve point-count formula](https://www.staff.science.uu.nl/~oort0109/EigArt-HistpRH-2016.pdf) gives \(|S|=q+1+2\sqrt q\) on these fields. The construction has \(n=q^3+2q^{3/2}-2\sqrt q-1\) and
\[
 e=\tfrac12 q^2(q^2+1)(q-1)+(q+2\sqrt q)(q-1)(q^2-q)
  =\tfrac12 n^{5/3}+\tfrac12 n^{4/3}+\tfrac13 n^{7/6}+O(n).
\]
This increases the lower-order term along this sequence and leaves the leading coefficient at \(1/2\).

## Full-degree covariance and a smaller link imbalance loss

One further unrestricted improvement is
\[
 \limsup_n\frac{\operatorname{ex}(n,K_{4,4}-M_2)}{n^{5/3}}
 < \frac12(1111/1000)^{2/3}<0.536348.
\]
In the oriented-link notation, the pointwise squared-row bound implies \(d(x)\le\sqrt2 P_0-(\sqrt2-1)p(x)\). Indeed \(W^2-Q^2/2\ge(P+Q/\sqrt2)^2\) and the integral of \(P+Q/\sqrt2\) is \((d(x)+(\sqrt2-1)p(x))/\sqrt2\). Consequently
\[
 K_r\le\sqrt2 P_0 p-Mp-(\sqrt2-1)p_2,\qquad
 K_c\le\sqrt2 Q_0 q-Mq-(\sqrt2-1)q_2.
\]
Add \(\zeta\ge0\) times the sum of these upper bounds, written with everything on the left, before the final covariance and residual Cauchy–Schwarz step. This shifts both covariance coefficients upward by \(\zeta\) and adds
\[
 \zeta\bigl[X-\sqrt2(P_0p+Q_0q)+(\sqrt2-1)\Sigma\bigr]
\]
to the tested left side. If \(D_1,D_2\) are the squares of the shifted coefficients, then for \(v=\sigma_p+\sigma_q\),
\[
 H=D_1\sigma_p+D_2\sigma_q+\gamma^2\sigma_p\sigma_q
 \le \frac{D_1+D_2}{2}v+\frac{\gamma^2}{4}v^2+\frac{(D_1-D_2)^2}{4\gamma^2}.
\]
This follows by completing the square in \(\sigma_p-\sigma_q\). The older bound \(\max(D_1,D_2)v+\gamma^2v^2/4\) is still valid. For either bound the lower estimate tested at the two \(\Sigma\) endpoints is concave in \(\Sigma\). Thus the certificate may use either bound on a box where it verifies both endpoints with that bound. The [exact arithmetic check](scripts/check_domino_support_capacity.py) gives the envelope with \(A=1111/1000,\ C=21/20,\ \lambda=24/25,\ \gamma=35,\ \tau=2707/10^5,\ \zeta=163/10\).

In the padded-link sum write \(a=d(u), b=d(v)\) and \(\mu=\bar d\). Instead of bounding the imbalance multiplier by a maximum-degree expression, use
\[
 z^2\sqrt{ab(a+b)}
 \le \left(\frac{(a-\mu)^2}{a}+\frac{(b-\mu)^2}{b}\right)
       \sqrt{\frac{ab}{a+b}}.
\]
For a fixed \(u\), the average of the square-root factor over its neighbors is at most \(b_u^{1/4}/\sqrt2\), where \(b_u=\sum_{v\sim u}d(v)\). This follows by concavity as a function of \(b\) and then the arithmetic–geometric mean inequality with \(b\) replaced by \(b_u/a\). On the record sequences the pair-codegree cap gives \(b_u\le(3/0.89+o(1))n^{4/3}\), including the diagonal summand \(d(u)\). The coefficient of \(r-1+s\) in the spectral argument can therefore be taken as \(K=C(3/0.89)^{1/4}\). The exact check confirms \(K<4A/3\). The same block fourth-moment argument gives the asserted global bound, with equality excluded by the same pair-concentration contradiction as before.

### Quantitative deletion bounds from the same radius calculation

In the variable-radius model let \(r_C,r_O\) be the number of deleted cross and old edges in a spanning \(J\)-free thinning. Then
\[
 M=O\bigl(q^2+r_C/q^2+\sqrt{qr_O}\bigr)
\]
for \(M\) new centers. If instead \(R\) old vertices were deleted and all surviving old and cross incidences are retained, then \(M=O(q^2+R)\) for \(R\le\delta q^3\) with a sufficiently small absolute \(\delta\).

Choose the larger of the radius-\(s\) subset of new labels and its complement. The spectral bound and the exceptional-pair estimates give \(\Omega(M^2)\) compatible pairs on that choice if \(M\) exceeds a sufficiently large constant times \(q^2\). The radius-\(s\) subset has the same conclusion directly since its nonisotropic pairs at distance other than \(4s\) are compatible. Let \(d_0(a)\) be the original cross degree on old rows into the chosen labels. The full incidence matrix \(L\) from old rows \(a\) to all center-radius columns \((x,r)\) satisfies
\[
 LL^{\mathsf T}=(q^3-q^2)I+q^2\mathbf1\mathbf1^{\mathsf T},
\]
because off-diagonal common columns count the solutions of \(Q(a-x)=Q(a'-x)\), a nonconstant affine-linear equation. Therefore, if \(\mu\) is the mean of \(d_0\), then \(\mu=O(M/q)\) and \(\sum_a(d_0(a)-\mu)^2=O(q^3M)\).

For edge deletions the cross charge weighted by \(d_0(a)\) is \(O((M/q)r_C+q^3 M)\), by using the bound \(2\mu\) for low-degree rows and \(d_0(a)^2\le4(d_0(a)-\mu)^2\) for the rest. The corresponding directed old-edge charge is \(O(q^2 r_O+q^3 M)\): split at a sufficiently large constant times \(q^2\) and use the original old degree \(O(q^2)\) to bound the high-degree contribution by the same tail second moment. The [circle-charging argument](#stability-under-edge-deletions-with-a-positive-proportion-of-new-centers) requires a total charge \(\Omega(qM^2)\), since each compatible pair either has a new sphere with at least \(|C|/10\) missing edges to its circle \(C\), or is in a group of at most three good new spheres and has an old center with at least \(|C|/10\) missing edges to \(C\). Comparing gives the displayed edge-deletion bound.

For vertex deletion, circles left with fewer than four old points each require \(\Omega(q)\) lost row incidences. Their compatible pairs number at most
\[
 O\!\left(q^{-1}\sum_{a\ {\rm removed}}d_0(a)^2\right)
 =O(RM^2/q^3+q^2M).
\]
On any other compatible circle there are at most three new vertices, since four would give \(K_{4,4}\) using only retained cross edges. Lift a sphere of center \(x\) and radius \(r_x\) to \((x,r_x-Q(x))\in\mathbb F_q^4\). The new labels whose spheres contain a fixed nonzero-radius circle lie on an affine line: their centers lie on its normal line, and the lifted last coordinate varies affinely along that line by the radius equation. The two old centers for the circle lift to points on the same line with radius \(s\). For any discarded old center, the lines through its lift containing at least two new labels number at most \(M\), since their new labels away from that common point are disjoint. Each good circle of this kind supplies at most three compatible pairs. A compatible pair not yet charged needs a discarded endpoint center, since otherwise its complete bipartite witness survives. Thus \(M^2=O(RM^2/q^3+q^2 M+RM)\); taking \(\delta\) small proves the vertex-deletion bound.

## A matching comparison with the three-edge path deletion

Put \(H=K_{4,4}-E(P_4)\), where the missing edges form a three-edge path. Then
\[
 \operatorname{ex}(n,K_{4,4}-e)\ \ge\ \operatorname{ex}(n,H)+\Omega(n^{2/3}).
\]
This compares \(J\) with a thirteen-edge pattern rather than either of the two fourteen-edge candidates.

Take an extremal \(H\)-free graph \(G\). Since \(H\subset F\), Theorem M gives \(e(G)=O(n^{5/3})\) and \(\sum_x d(x)^2=O(n^{7/3})\). Choose a uniform maximum matching on the complete vertex set. The expected number of pairs that are already edges of \(G\) is \(O(n^{2/3})\). Call two matching pairs conflicting when there are at least two old edges between them. Two disjoint old edges form a potential conflict only if their four endpoints are matched across the old edges, with probability \(O(n^{-2})\). Two old edges sharing a vertex form a potential conflict only if their other endpoints are matched to each other, with probability \(O(n^{-1})\). By summing over the two types, the expected number of conflicts is
\[
 O\bigl(e(G)^2/n^2+\textstyle\sum_x d(x)^2/n\bigr)=O(n^{4/3}).
\]
Thus some realization has \(\Omega(n)\) pairs that are not old edges and \(O(n^{4/3})\) conflicts. In their conflict graph take an independent set of size \(\Omega(n^{2/3})\) by the degree-sum independence bound, and add all its pairs as edges of \(G\).

Every copy of \(J\) in the resulting graph would use a matching of new edges. It cannot use three: each pair of its new edges has at most one old cross edge between its endpoints and would demand a missing entry, whereas \(J\) misses only one. If it uses exactly two, the missing edge lies between their endpoints, so the two added edges together with the missing edge are the three-edge path of deletions. Removing the new edges would give \(H\) in \(G\). If it uses exactly one, removing it leaves either \(F\) or \(F'\), both containing \(H\), since their two deletions can be extended to the three-edge path. Using no new edge is also impossible. This proves the inequality.

## A dense obstruction to large matching augmentations

There is a sequence of \(F=K_{4,4}-M_2\)-free graphs on \(n\) vertices with \((1/2+o(1))n^{5/3}\) edges in which the largest matching that can be added while avoiding \(J=K_{4,4}-e\) has size \(\Theta(n^{1/3})\). In fact a set of \(O(n^{1/3})\) vertices meets every individually safe nonedge.

Use the elliptic cone with old adjacency \(B=1\), discarding the distinguished scalar fibre \(\langle u\rangle\). For odd \(q\) choose a norm level \(s=-1/(\xi+\xi^{-1})\) as in the tangent construction, with \(s\ne\pm1\). This is possible for all sufficiently large fields by excluding finitely many values of \(\xi\). From the tangent plane retain only three full vertical fibres, at three distinct last coordinates of norm \(s\). Denote their union by \(D\). Its \(3q\) labels are independent under \(B=1\). The original tangent avoidance proof applies to this restriction, and the equivalence of \(F\)- and \(J\)-avoidance in the pairing-one model then gives \(F\)-avoidance. The old order is \(q^2(q-1)\) and each old vertex has \(q^2-1\) old neighbors, so this has the stated density.

We show that adding any nonedge \(xy\) between old vertices gives \(J\). Orient the pair so that \(y\) has a neighbor \(d\in D\) with \(Q(x-d)\ne0\). If \(x\) and \(y\) have different directions, write them with their nonzero second coordinates \(b_x,b_y\) in the original tangent coordinates. On each vertical fibre of \(D\) there is exactly one label \(d=(a,0,z)\) with \(B(y,d)=1\), given by \(a=(1+\operatorname{Tr}(z_y z^q))/b_y\). The equation \(Q(x-d)=0\) is \(B(x,d)=-s\), a nonconstant affine-linear equation in \(z\) because \(z_x/b_x\ne z_y/b_y\). It meets the norm circle in at most two points, leaving one of the three fibres. If \(x=\alpha y\), the bad value is \(\alpha=-s\); one of the two orientations avoids it since \(s^2\ne1\).

Put \(m=x-d\), \(\tau=B(y,x)\ne1\), and take a direction \(E\) in \(y^\perp\). The two quadratic forms on this three-dimensional space that will be used are
\[
 f(E)=B(d,E)^2+4sQ(E),\qquad
 g(E)=B(m,E)^2-4Q(m)Q(E).
\]
The first is nondegenerate because \(Q|_{y^\perp}\) has radical \(\langle y\rangle\) and \(B(d,y)=1\). The second is, up to a nonzero factor, the norm form of the orthogonal projection of \(E\) onto \(m^\perp\). This projection gives an isomorphism from \(y^\perp\) to \(m^\perp\), since \(Q(m)\ne0\) and \(B(y,m)=\tau-1\ne0\). Thus \(g\) is nondegenerate as well.

The forms cannot be proportional. Evaluating at \(y\) would give \(g=(\tau-1)^2 f\). Comparing the linear terms in the substitutions \(E\mapsto E+t y\) would give \(B(m,E)=(\tau-1)B(d,E)\) on \(y^\perp\), so \(x=\tau d+k y\) for some \(k\). Matching the coefficients of \(Q(E)\) gives \(Q(m)=-s(\tau-1)^2\), so \(k=s\tau^2\). The equation \(Q(x)=0\) then gives \(s\tau^2(\tau-1)=0\). Since \(\tau\ne1\), this forces \(x=0\), impossible.

For distinct nondegenerate ternary forms over an odd field, a positive proportion of projective directions give a nonzero square for the first and a nonsquare for the second. One proof is to slice into affine lines in any direction at which neither form vanishes. All but \(O(q)\) quotient labels give squarefree quadratics with disjoint roots, since the individual discriminants are nonzero polynomials and the two projective conics have at most four common points over the algebraic closure. The single and product character sums are then \(O(q^{5/2})\) by the one-variable Weil bound. Excluding \(O(q)\) projective directions preserves existence.

Apply this to \(f,g\). With \(Q(E)\ne0\), the square \(f(E)\) is the discriminant of the equation for old cone points on the affine line \(d+\langle E\rangle\). It supplies two old columns \(p,p'\), neither on the discarded axis after excluding at most one direction, since each is adjacent to \(y\). In the projective plane \(m^\perp\), the conic of isotropic vectors has a secant on \(E^\perp\) exactly when \(g(E)\) is nonsquare. Indeed the binary form of the line has discriminant square class \(\chi(-\det(Q|_{m^\perp})Q(\pi_{m^\perp} E))=-\chi(g(E))\), using the nonsquare determinant of the ambient elliptic form. Exclude the \(O(q)\) directions whose lines pass through any conic point at infinity for the affine slice \(B(r,d)=1\). The secant now gives two old rows \(r,r'\) with
\[
 B(r,d)=B(r,x)=1,\quad B(r,E)=0,
\]
and similarly for \(r'\). They cannot lie on the discarded axis because they see \(d\).

The old common neighbors of \(d,p,p'\) form the affine cone section dual to their line. Equivalently, it is the common old neighborhood of \(p,p'\), of size \(q+1\) before discarding the axis because these distinct cone vectors span a hyperbolic plane. At most one vertex is lost from that section. It contains \(y,r,r'\) and supplies a fourth old row \(r''\) outside the eight chosen positions. The rows \(y,r,r',r''\) and columns \(x,d,p,p'\) now give \(J\) once \(xy\) is added. The only possible missing edge is \(r''x\).

Therefore any matching augmentation avoiding \(J\) must meet \(D\) at each new edge and has size at most \(3q\). Conversely a matching of size \(\lfloor3q/2\rfloor\) within \(D\) is safe. A copy of \(J\) using two matching edges there would have both cross entries absent by independence of \(D\). If it uses one, its missing edge must meet that new edge by \(F\)-avoidance in the original graph. Orient the deficient endpoint as a row. The three full rows are then old, because the full column in \(D\) only sees the deficient row inside \(D\). Their dual affine line would contain all four columns, including that column in \(D\). The tangent line argument excludes four selected labels on such a line with old common neighbors. Thus this obstruction leaves safe edges inside \(D\). Finite tests found the asserted two-secant certificates on all 2,063 sampled old nonedges over the fields of order 11, 13 and 17.

## Exact comparison near the complete elliptic cone

Let \(U_0\) be the complete nonzero elliptic cone in four dimensions and use its polar pairing \(B=1\). There is an absolute \(\delta>0\) with the following property for all sufficiently large prime powers \(q\). Suppose a host consists of \(U_0\setminus R\) and a set \(D\) of nonisotropic labels, with \(|R|\le\delta q^2\), and it keeps exactly the edges at pairing one. If it avoids \(F=K_{4,4}-M_2\), then \(D\) is independent. At host order \(q^3\), the maximum edge count in this class is exactly the earlier undecorated tangent count. For the odd fields with \(-3\) square, the fifteen-edge-free antipodal tangent construction strictly exceeds it.

To prove independence, suppose \(d,e\in D\) have \(B(d,e)=1\). In the projective directions of \(e^\perp\) consider the directions of affine lines through \(d\) containing two old cone vertices. These occupy \((1/2+o(1))q^2\) directions. In odd characteristic, the discriminant is \(B(d,E)^2-4Q(d)Q(E)\) for a representative \(E\in e^\perp\). This is a nondegenerate ternary form. Indeed \(Q|_{e^\perp}\) is nondegenerate, and the matrix determinant lemma for the rank-one term gives the extra factor \(1-Q(\pi_{e^\perp}d)/Q(d)=1/(4Q(d)Q(e))\). The nonzero square values lie on \((1/2+o(1))q^2\) directions, after omitting the \(O(q)\) directions with \(Q(E)=0\).

In characteristic two, normalize \(B(d,E)=1\), omitting a projective line of directions. Such \(E\) form an affine plane parallel to \(d^\perp\cap e^\perp\), whose binary polar form is nondegenerate since \(B(d,e)=1\). The secant test is \(\operatorname{Tr}(Q(d)Q(E))=0\) and \(Q(E)\ne0\). The quadratic character sum for the additive trace character on this affine plane has absolute value \(q\), giving the same count. Interchanging \(d,e\) gives a dense family of secant directions in \(d^\perp\).

For each line \(L=d+\langle E\rangle\) from the first family, an old vertex pairs to one with all of \(L\) exactly when it is an old common neighbor of its two old secant endpoints. These form an affine conic of size \(q+1\), since the endpoints span a hyperbolic plane. Deleting \(R\) destroys at most \(r=|R|\) of the original secants outright, since their old endpoints are distinct on distinct lines through \(d\). It makes at most \(O(r)\) further secants have fewer than eight old vertices surviving in their dual conic. In fact each deleted old vertex \(v\) contributes to at most \(q+1\) conics in the count, since its direction condition is \(E\in e^\perp\cap v^\perp\), a two-dimensional subspace because \(v\) is isotropic and \(e\) is not. Losing a conic requires at least \(q-6\) such deletions. Apply the same pruning to the other family and choose \(\delta\) small enough that both still have size \(\Omega(q^2)\) with an absolute constant.

The pairing between \(e^\perp\) and \(d^\perp\) is nondegenerate because \(B(d,e)=1\). Their projective orthogonality incidence matrix has degree \(q+1\) and second singular value \(\sqrt q\), by counting intersections of two distinct projective lines. Thus the remaining families have perpendicular directions \(E,E'\). The corresponding lines through \(d,e\) pair wholly to one, so give a \(K_{3,3}\) using each special label and its two old endpoints. No old endpoint occurs on both sides because it would pair to one with itself, impossible for an isotropic label. Each dual conic has enough surviving old candidates to extend by one vertex on each side, choosing distinct vertices. Those extensions give \(J\), so also \(F\). This proves that \(D\) is independent.

For the edge comparison, the old cone has degree \(q^2\) and off-constant spectral norm at most \(q\). To verify the latter, label its scalar fibres by the \(q^2+1\) isotropic directions and decompose in multiplicative characters of the scalar. The trivial character acts by the complete graph on the directions. For a nontrivial character \(\chi\), the block between affine chart directions is convolution by \(\chi(N(w))\), with zero on \(w=0\), possibly with \(\chi\) conjugated. This is a nontrivial multiplicative character of \(\mathbb F_{q^2}\) and all its nonconstant additive Fourier coefficients have absolute value \(q\); its constant coefficient is zero. The omitted direction couples only with the constant vector of the chart, with norm \(q\). This gives the asserted norm for the whole graph.

Every nonisotropic label has \(q^2-q\) neighbors in the complete old cone. Write \(D_0=q^2-q+1\), the number of extra labels needed at order \(q^3\) when \(R\) is empty, and let \(e_0=e(U_0)+D_0(q^2-q)\). Independence of \(D\) and \(|D|=D_0+r\) now give
\[
 e(U_0\setminus R\ \cup D)-e_0=-qr+e(R)-e(R,D).
\]
The spectral bound gives \(e(R)\le q^2 r^2/(2|U_0|)+qr/2<qr\) for \(0<r\le\delta q^2\) and large \(q\), if \(\delta<1\). Thus the maximum is attained with \(r=0\) by the independent tangent extension. The separately verified antipodal decoration adds \(|U_0|/2\) at the same order for the indicated odd fields. This proves a strict comparison against the entire specified neighborhood of the cone. There is no reduction of unrestricted extremizers to that neighborhood.

### Arbitrary edges among the added labels

The same strict comparison holds if the graph on \(D\) is arbitrary, while the old and cross edges still use \(B=1\) and \(r\le\delta q^2\). In an \(F\)-free host, any edge between distinct labels \(d,e\in D\) must have \(e=d/Q(d)\). This map is an involution, so the extra edges cost at most a matching in the upper bound. We prove the claim for a sufficiently small absolute \(\delta\).

The pairing-one case above applies without any assumption about other edges of \(D\), so suppose \(B(d,e)\ne1\) and \(e\ne d/Q(d)\). Form a bipartite graph \(L\) from the pairing-one edges between old cone neighborhoods \(U=N_0(d)\) and \(X=N_0(e)\), in distinguished copies if they overlap. The old labels here initially range over the full cone; we account for deletions below. A domino with distinct labels in \(L\) gives \(F\) when joined to the added labels: put \(e\) on the \(U\) side and \(d\) on the \(X\) side. The domino has the two missing entries on different rows and columns.

Here are two elementary facts about the full cone. The common old neighborhood of a nonisotropic label \(a\) and an isotropic label \(v\) has size at most \(2q\). The two independent pairing constraints define an affine plane. Its restriction of \(Q\) is a nonzero polynomial of degree two, because the elliptic form has no two-dimensional totally singular subspace. Moreover the common neighborhood has size exactly \(q+1\) if \(t=B(a,v)\) differs from both \(0\) and \(Q(a)\). Indeed the span of \(a,v\) is hyperbolic, and the unique vector in the span satisfying the two constraints has norm \((t-Q(a))/t^2\). Its orthogonal complement is an anisotropic binary norm form, with \(q+1\) points over a prescribed nonzero value. Finally, an affine line containing an old neighbor of \(v\) and lying wholly in \(B(v,-)=1\) cannot lie wholly in the cone. An affine line on the cone is radial, since its isotropic direction and any cone point on it must be isotropic and orthogonal, hence proportional.

Call \(u\in U\) regular if \(B(e,u)\notin\{0,Q(e)\}\), and \(x\in X\) regular if \(B(d,x)\notin\{0,Q(d)\}\). For independent \(d,e\) there are only \(O(q)\) irregular points on each side: each exceptional value imposes a second affine plane constraint. If \(e=\lambda d\), the excluded reciprocal-norm case is precisely the exceptional regularity value, so all points on both sides are regular. The full graph \(L\) therefore has \((1+o(1))q^3\) edges, since \(|U|=|X|=q^2-q\) and every regular vertex has degree \(q+1\).

For a central edge \(ux\) with regular endpoints, set \(R_x=N_0(d)\cap N_0(x)\) and \(C_u=N_0(e)\cap N_0(u)\). These two conics have \(q+1\) points apiece. For \(w\in R_x\setminus\{u\}\), the three constraints from \(e,u,w\) cut out an affine line through \(x\). The constraint vectors are independent: \(u,w\) are independent because they are distinct and both pair to one with \(d\). If \(e\) were in their span, its coefficients would sum to one by pairing with \(x\), implying \(B(d,e)=1\). The direction \(E\) of the line is anisotropic, since it lies in the anisotropic orthogonal complement of the hyperbolic span of \(e,u\). Unless \(B(x,E)=0\), the line gives a second old point \(x'\in C_u\), distinct from \(x\), by solving \(Q(x+sE)=0\). This is a four-cycle containing \(ux\).

The exception \(B(x,E)=0\) implies \(w\in W=\langle e,u,x\rangle\). In fact \(e,u,x\) are independent: if \(e=\alpha u+\beta x\), then pairing with \(x\) gives \(\alpha=1\), and then \(Q(e)=B(e,u)\) contrary to regularity. The affine plane of \(R_x\) spans \((d-x)^\perp\). It cannot lie in \(W\), since \(B(e,d-x)=B(e,d)-1\ne0\). Thus at most two \(w\) lie in the exception, using the affine-line fact above. Also the resulting \(x'\) are distinct as \(w\) varies. Indeed any two distinct points of \(X\) with a common neighbor in \(U\) are independent, and cannot have \(d\) in their span since such a relation again gives \(B(e,d)=1\). Their common neighbors in \(U\) consequently lie on an affine line, with at most two old points. Hence \(u\) and \(w\) exhaust the common neighbors of \(x,x'\).

It remains to retain enough four-cycles at some central edge after deleting \(R\). On the \(X\) side, mark any \(x\) for which at least \(q/4\) points of \(R_x\) were deleted. The number of marks is at most \(8r\), since each deleted old point belongs to at most \(2q\) of these common neighborhoods. The same bound holds for \(u\) with \(C_u\). Deleting all marked, irregular or removed vertices on either side of \(L\) loses \(O(qr+q^2)\) edges, using the \(2q\) degree bound. For sufficiently small \(\delta\) there remains a central edge with neither conic marked. At most \(q/2\) of its four-cycles from the preceding paragraph are lost, because the \(w\) and their matched \(x'\) are each distinct. The remaining family contains a domino with distinct labels. Each single cycle has distinct labels because its successive vertices are adjacent old points and each opposite pair is distinct by construction. Fix one cycle. At most two other cycles reuse either of its two extra labels, as \(w\) and \(x'\) each occur at most once in their respective roles. Choose a second cycle outside these exceptions. The domino with the added edge \(de\) proves the claim.

At order \(q^3\), writing \(e_0,D_0\) as above, this expanded class thus has at most
\[
 e_0-qr+e(R)-e(R,D)+(D_0+r)/2\ \le\ e_0+D_0/2
\]
edges for all sufficiently large \(q\), by the same spectral bound for \(e(R)\). The antipodal decoration adds \(|U_0|/2>D_0/2\) to \(e_0\), giving the strict comparison for the expanded class at the same indicated odd fields. For the earlier three-fibre example we may choose the three norm-circle coordinates so that no two are negatives of each other. No pair of distinct special labels is then proportional. In that example adding an edge between special labels already creates \(F\), even though a matching among those labels preserves \(J\)-avoidance.

## Safe nonedges and exchanges for the adjacent deletion

Let \(G\) avoid \(F'=K_{4,4}-S_2\), where the two missing edges meet. Suppose \(xy\) is absent and \(W=N(x)\cap N(y)\) has at least six vertices. If adding \(xy\) creates \(J=K_{4,4}-e\), there is a witness in which both of the following hold:

- Some row \(a\) adjacent to \(y\) lies in \(N(y)\setminus N(x)\) and has at least two old neighbors in \(N(x)\).
- Some column \(p\) adjacent to \(x\) lies in \(N(x)\setminus N(y)\) and has at least two old neighbors in \(N(y)\).

Indeed the edge missing from \(J\) must be disjoint from \(xy\), since otherwise removing the new edge would leave \(F'\). Orient \(x\) as a row and \(y\) as a column, and write \(A\) for the three other rows and \(P\) for the three other columns. Then \(A\subset N(y)\), \(P\subset N(x)\), and each member of \(A\) has at least two neighbors in \(P\). Let \(P_0\) be the two columns of \(P\) not incident with the missing edge. If \(A\subset N(x)\), the rows \(A\) are complete to the four columns \(\{x,y\}\cup P_0\). Some \(z\in W\) belongs to neither \(A\) nor \(P_0\), because those sets together contain five vertices. The row \(z\) sees \(x,y\), giving \(F'\) in \(G\). This proves the first condition and reversing the bipartition proves the second.

Consequently the addition is safe if all vertices of one exclusive neighborhood have at most one neighbor in the opposite neighborhood. In particular this holds whenever one neighborhood is contained in the other. If both exclusive neighborhoods have size at most one, the witness must have two vertices of \(W\) in \(A\) and two in \(P\). The four vertices are distinct and at least three of their four cross edges are present in \(G\). Thus a second sufficient condition is that both exclusive neighborhoods have size at most one and \(G[W]\) has no three-edge path.

The common-neighborhood threshold in the containment criterion can be sharp. On vertices \(x,y,a,b,c,p,q,r\), take all edges from \(\{a,b,c\}\) to \(\{p,q,r\}\) except \(cr\), all edges from \(x\) to \(\{a,b,c,p,q,r\}\), and all edges from \(y\) to \(\{a,b,c,p,q\}\). Here \(N(y)\subset N(x)\) and \(|W|=5\), but adding \(xy\) gives \(J\) with the missing edge \(cr\). In the original graph a triple containing \(r\) has at most three common neighbors since \(r\) has degree three. Among the other triples the only one of codegree at least four is \(\{a,b,c\}\), whose common neighbors are \(\{x,y,p,q\}\). To see this, a triple containing both \(p,q\) has at most three common neighbors because each third vertex sees at most three of \(\{x,y,a,b,c\}\); a triple containing exactly one of \(p,q\) has at most three common neighbors for the same reason. Of the triples in \(\{x,y,a,b,c\}\), those containing \(x\) or \(y\) and a member of \(\{a,b,c\}\) have at most three common neighbors other than possibly the opposite root. That root is excluded because \(xy\) is absent. The only possible fourth row for the indicated \(K_{3,4}\) is \(r\), which sees only \(x\) among its four columns. The graph therefore avoids \(F'\).

A family of \(\nu\) disjoint individually safe pairs can be reduced to a simultaneous safe matching. Join two pair blocks in an auxiliary graph if any old edge runs between them. If that graph has \(b\) edges, it has an independent set of size at least \(\nu^2/(2b+\nu)\), by the random-order bound followed by Cauchy-Schwarz. For the chosen blocks, a copy of \(J\) using two matching edges would miss both cross entries between the matched pairs. A copy using only one contradicts its individual safety. In particular a linear number of disjoint pairs satisfying the containment criterion gives an augmentation of order at least \(n^{1/3}\), as \(b=O(n^{5/3})\).

There is also a strict exchange on three independent vertices. Suppose \(X=\{x,y,z\}\) has at least four common neighbors \(W\) and \(\sum_{v\in X}|N(v)\setminus W|\le2\). Delete these at most two exclusive edges and add the triangle on \(X\). The intermediate graph avoids \(F'\) and the vertices of \(X\) have identical neighborhoods. A copy of \(J\) using a single triangle edge is impossible by the adjacent-deletion twin argument above. If it uses two, it has two vertices of \(X\) on one side and one on the other. The other three columns on the latter side belong to \(W\), because a column outside \(W\) would miss both twin rows. Each of the two non-twin rows sees at least two of these three columns. Choose a fourth column in \(W\) and choose one of the two non-twin rows distinct from it. The three twins as full rows and this extra deficient row give \(F'\) before the triangle was added. Thus the exchange gains at least one edge and preserves \(J\)-avoidance. Any of these safe pairs or exchanges in an \(F'\)-extremizer would settle the comparison at its order. No such structural assertion about unrestricted extremizers is known here.

## A bipartite-host augmentation for both deletion types

Let \(G\) be any bipartite \(J\)-free graph. On each part independently add a graph of maximum degree two and without a four-cycle. The resulting graph is still \(J\)-free. To see this, examine the numbers in each side of a putative \(J\) from either one of the original parts. If that part has vertices on both sides of \(J\), its internal required edges form a complete bipartite graph with at most one missing entry. The positive sizes cannot include a four, by the degree cap. They cannot include two and three, or both be at least three, since those possibilities contain a four-cycle even after one deletion. If one original part occurs on both sides then so does the other, since a full side of four from one part would already violate the degree cap. Of the remaining possibilities only sizes \((2,2)\) for both parts or \((1,3)\) and \((3,1)\) can sum to four on both sides. Each part would need a missing entry in either scenario. This contradicts the single available missing edge. Therefore the copy uses only the original crossing edges, which was excluded.

Taking a cycle on each part of size at least five, and a path on each smaller nonempty part, adds at least \(n-2\) edges. Thus an extremizer for either deletion type that can be made bipartite by deleting fewer than \(n-2\) edges would give a strict comparison at its order. This hypothesis is additional to forbidden-pattern avoidance and is not established for unrestricted extremizers.

### Comparison with more old labels removed

Keep the old and cross edges given by \(B=1\), and allow arbitrary edges within the nonisotropic set \(D\). At order \(q^3\) there is an absolute constant \(c>0\) for which the antipodal \(J\)-free construction is denser than every such \(F\)-free host in either of the following ranges, over the same odd fields with \(-3\) square and sufficiently large \(q\).

1. The deletion size \(r=|R|\) satisfies \(r\le (3/2)q^2\) or \(4q^{5/2}\le r\le c q^3\).
2. The deletion size is any \(r\le c q^3\) and \(D\) lies in one affine hyperplane, or is covered by two affine hyperplanes parallel to tangent planes of the cone.

We use a local version of the preceding two certificates. Call \(d\in D\) bad if \(|N_0(d)\cap R|\ge \epsilon q^2\) for a sufficiently small absolute \(\epsilon>0\), and let \(b\) count bad labels. Any extra edge between two labels which are not bad is a reciprocal-norm pair. For \(B(d,e)\ne1\), the robust domino proof uses only old vertices in \(N_0(d)\cup N_0(e)\), so apply it to the deletion set restricted to that union. For \(B(d,e)=1\), the same restriction applies: the secant endpoints through \(d\) lie in \(N_0(e)\), and the old points on their dual conics lie in \(N_0(d)\), with the reverse roles for the other family.

Write \(t=|D|=D_0+r\). The edges on \(D\) are thus bounded by
\[
 e(D)\le \tfrac12t+O(b t^{3/4}+t).
\tag{C.1}
\]
For the edges meeting bad labels, count them in the bipartite graph from the \(t\) labels to the \(b\) bad labels. A \(K_{4,4}\) there would use distinct labels even across the two parts, since no vertex is adjacent to itself. It would give \(F\). Counting four-subsets of the bad neighborhood of each label gives \(\sum_{v\in D}\binom{d_{\rm bad}(v)}4\le3\binom b4\), which proves the error bound in (C.1). The other edges form a matching.

The ambient pairing-one matrix on the \(q^4-1\) nonzero vectors, including its possible diagonal entries, has row sum \(q^3\) and off-constant spectral norm at most \(q^{3/2}\). Its square has diagonal \(q^3\), entries zero between distinct proportional labels, and entries \(q^2\) between independent labels. Equivalently the square is \(q^2{\bf1}{\bf1}^{\mathsf T}+q^3I-q^2C\), where \(C\) is the positive semidefinite matrix of belonging to the same scalar fibre. Put \(p=q^3/(q^4-1)\). If \(r\le c q^3\), the mean \(pr\) of the lost-neighbor count is below \(\epsilon q^2/2\) by choosing \(c\) sufficiently small. Its total squared deviation is at most \(q^3 r\). Hence \(b=O(r/q)\). Also
\[
 e(R,D)\ge prt-q^{3/2}\sqrt{rt}.
\tag{C.2}
\]

The exact edge difference from the undecorated tangent count is \(-qr+e(R)-e(R,D)+e(D)\). For \(r\le(3/2)q^2\) we have \(e(R,D)\ge\epsilon bq^2\), absorbing \(O(b t^{3/4})\) in (C.1), since \(t=O(q^2)\). The cone spectral inequality gives \(e(R)\le q^2r^2/(2|U_0|)+qr/2\). Maximizing the resulting quadratic over \(0\le r/q^2\le3/2\) bounds the edge excess by \((3/8+o(1))q^3\), below the antipodal gain \(|U_0|/2\). If \(r\ge4q^{5/2}\), (C.2) gives \(e(R,D)\ge(3/4-o(1))r^2/q\), using \(t=(1+o(1))r\). Also \(e(R)\le(1/2+o(1))r^2/q\), and (C.1) with \(b=O(r/q)\) gives \(e(D)=o(r^2/q)\). This proves the first range.

For the second range, let \(H=h+W\) be one of the affine hyperplanes. Each old label \(x\notin W^\perp\) prescribes an affine plane in \(H\) by \(B(x,-)=1\). There are at most \(q-1\) exceptional old labels in \(W^\perp\). Their conditions on \(H\) hold either everywhere or nowhere. Every affine plane occurs at most twice among the other old labels. Indeed proportional restrictions to \(W\) mean the projective directions of the old labels lie on one projective line through the point of \(W^\perp\), and a projective line meets the elliptic quadric in at most two points. For each resulting old direction, different nonzero scalars give different affine planes in \(H\). If \(W\) is a linear tangent plane, its orthogonal point already lies on the elliptic quadric, so the multiplicity off \(W^\perp\) is at most one.

The affine point-plane incidence matrix in \(H\) has off-constant singular value \(q\). For its point Gram matrix, each point lies on \(q^2+q+1\) planes and two distinct points lie on \(q+1\) planes. Centering plane rows by their point mean \(1/q\) therefore gives operator norm \(q\). The multiplicity result bounds the squared norm of the weighted plane deletions by \(2r\), or \(r\) in the tangent case. The lost-neighbor counts on \(H\) have mean at most \(r/q+q\), including the uniform contribution of the exceptional labels, and their sum of squared deviations from this mean is \(O(q^2r)\). Thus \(b=O(r/q^2)\) when \(D\) is contained in \(H\), or when it is partitioned between the two stated tangent-parallel hyperplanes.

In one general hyperplane the deviation in incidence with \(D\) is at most \(\sqrt2 q\sqrt{rt}\). In two tangent-parallel hyperplanes the separate bounds sum to at most the same quantity, by Cauchy-Schwarz on the two sizes of the partition of \(D\). Ignoring exceptional rows costs at most \(O(t)\) in the mean term. In either case,
\[
 e(R,D)\ge rt/q-\sqrt2 q\sqrt{rt}-O(t).
\tag{C.3}
\]
If \(r/q^2\to\infty\), the error in (C.3) and the bound (C.1) using \(b=O(r/q^2)\) are both \(o(r^2/q)\). The edge difference is then negative by comparison with the cone bound on \(e(R)\). Otherwise, along any subsequence with \(r/q^2\to\theta<\infty\), (C.1) gives \(e(D)=O(q^2)\). The upper limiting edge difference divided by \(q^3\) is at most
\[
 -\theta^2/2-3\theta/2+\sqrt{2\theta(\theta+1)}<9/20.
\]
For the strict inequality, compare the square root with \(\theta^2/2+3\theta/2+9/20\) and square. The difference is \(\theta^4/4+3\theta^3/2+7\theta^2/10-13\theta/20+81/400\), positive since the remaining quadratic has negative discriminant. The antipodal gain divided by \(q^3\) tends to \(1/2\), proving the second range. These comparisons leave arbitrary \(D\) and intermediate deletion sizes unresolved, and do not provide a reduction from general graphs to the pairing model.

## Safe matching edges from four-side coverage

Let \(G\) avoid \(F=K_{4,4}-M_2\). A nonedge \(xy\) is unsafe for \(J=K_{4,4}-e\) exactly when it has the following certificate in one orientation. There are disjoint sets \(A,C\) of three rows and four columns, with \(x\notin A\cup C\), such that \(G[A,C]\) is complete, \(y\in C\), and \(x\) has exactly two neighbors in \(C\). These neighbors are distinct from \(y\). Sufficiency follows by adjoining \(x\) and the new edge. Necessity follows because the missing edge of the new \(J\) must meet the added edge, or else removing the added edge leaves \(F\). Orient the deficient endpoint as \(x\).

It follows that vertices outside the four-vertex side of every \(K_{3,4}\) form a clique in an \(F\)-free, \(J\)-saturated graph, so there can be at most seven such vertices. More generally an independent set of such vertices supports any matching as a simultaneous safe addition: the certificate excludes a single new matching edge, and two would leave both cross entries between their endpoints absent. There is a separate local test even for vertices that do lie on a four-side. The same certificate requires a \(K_{3,2}\) between three old neighbors of \(y\) and two old neighbors of \(x\). Thus if \(N(x)\subseteq N(y)\) and the graph induced by \(N(y)\) has no \(K_{2,3}\), then \(xy\) is safe. This condition also applies with \(x,y\) exchanged, and to comparable neighborhoods in a triangle-free host.

One can insert a certificate locally while retaining \(F\)-avoidance, provided the three attachment vertices have no original common neighbor. Fix a triple \(T=\{y,p,q\}\) of original vertices with empty common neighborhood. Adjoin a vertex \(w\) and three vertices \(A\), putting in the complete bipartite graph between \(A\) and \(T\cup\{w\}\), with no other new edges. Every nonedge \(xy\) from an original vertex \(x\notin T\) adjacent to \(p,q\) now gives \(J\) on addition. Yet the graph remains \(F\)-free. A copy contained on the gadget side is impossible because that side has just seven labels. Any spanning copy would be split by at most three roots. In \(F\), deleting fewer than three vertices leaves a connected graph. Deleting three can disconnect it only by isolating a single deficient vertex whose entire three-vertex neighborhood was deleted. Indeed a mixed deletion of three vertices leaves a \(2+3\) bipartition whose two vertices on the smaller side share a neighbor and have every other vertex attached to at least one of them. A deletion wholly on one side leaves a star with at most one isolated vertex. If the isolated vertex lies in the original graph it would be a common neighbor of \(T\). If it lies on the gadget side, the other side of \(F\) must have two original vertices complete to \(T\), since one of its two missing edges is incident with the isolated vertex and only one other entry can be missing. Both possibilities are excluded. The insertion can be repeated at distinct original triples with empty common neighborhood because the new vertices are complete to at most their own three original roots. This produces certificates for selected old nonedges but gives no saturation guarantee for the new vertices.

## Decorating the distinguished axis

In the construction with both tangent decorations, one may replace the antipodal matching on the distinguished axis \(\langle u\rangle\setminus\{0\}\) by any \(J\)-free graph. The complement of the axis retains the old antipodal matching and the new vertical-fibre decorations. The graph remains \(J\)-free. This gains \(\operatorname{ex}(q-1;J)-(q-1)/2\) beyond the preceding bound with both decorations, at the same order \(q^3\) and over the same fields.

As before, a copy spanning multiple fibres has at most one row and at most one column in each fibre, since outside any fibre a vertex has at most one neighbor in it. If there is no added axis edge in a proposed copy, both existing decorations were already proved safe. An added antipodal axis edge can also be used in the earlier proof because a spanning copy uses only one edge from that fibre. A copy entirely inside a fibre is ruled out by construction. It remains to rule out a spanning copy with an axis edge whose scalar ratio is not minus one. If the copy has no vertex from \(D\), the scalar-fibre theorem applies directly.

No vertex of \(D\) is adjacent to the axis. With both ends of the axis edge used, there can be just one vertex of \(D\) in the copy, and it supplies the sole missing edge, with the opposite axis endpoint. Thus no new vertical edge is used. If another old added edge were present, it would be antipodal. Both cross entries between its matched pair and the axis pair would be present, since the missing entry already meets \(D\). Symmetry of the pairing forces their scalar ratios to agree, contrary to the ratio on the axis edge. Hence that edge is the only addition. Orient its deficient end as a row. The three other rows are old cone vertices and pair to one with all four columns. These rows are affinely independent, as no line avoiding the origin contains three old cone vertices. Their dual affine line would contain four selected labels including both a point of the axis and a point of \(D\), which the tangent-line argument excludes.

The [exhaustive checker](scripts/check_tangent_decorations.py) now also tests the complete graph on the axis at \(q=7\). It gives 9,444 edges on 343 vertices without \(J\), compared with 9,432 before this extra decoration.

## A stronger edit cost on a retained cone core

Use the full old elliptic cone over an odd field and its pairing-one graph \(A\). Delete \(r\) original edges and add arbitrary previously absent edges, obtaining an \(F=K_{4,4}-M_2\)-free graph. There are absolute constants \(c,C>0\) such that, for \(r\le c q^5\) and large \(q\), a set \(Z\) of at most \(Cr/q^2\) vertices meets all but at most \(Cr/q^2\) of the added edges. If every vertex loses at most \(\epsilon q^2\) old edges for a sufficiently small \(\epsilon>0\), one may take \(Z\) empty. This strengthens the earlier \(O(r/q)\) bound on additions at low-loss endpoints by using the degree cap in a dense retained core.

Let \(B\) consist of the vertices that lose more than \(\epsilon q^2\) old edges. Then \(b=|B|\le2r/(\epsilon q^2)\). Starting from \(B\), add vertices to \(Z\) as long as they have more than \(\epsilon q^2\) old neighbors already in \(Z\). If \(b>0\) and the process reached \(2b\) vertices, it would have more than \(\epsilon q^2 b\) old edges on that set. The cone spectral inequality instead gives
\[
 e_A(Z)\le \frac{q^2(2b)^2}{2|U_0|}+qb<\epsilon q^2 b
\]
for sufficiently small \(c\) and large \(q\), a contradiction. For \(b=0\) no vertex is added. Thus \(|Z|\le 2b\). All vertices outside \(Z\) lose at most \(\epsilon q^2\) old edges by the edit and at most \(\epsilon q^2\) old neighbors by restricting to the complement of \(Z\). The resulting graph on that complement has minimum degree at least \((1-2\epsilon)q^2\) and order \(\Theta(q^3)\). Its maximum degree is \(O(q^2)\) by the minimum-degree cap for \(F\)-free graphs.

Use the [local maximality certificate count](partial.md#local-maximality-of-the-elliptic-cone-for-the-matching-deletion) on just the added edges outside \(Z\). Let \(M\) be this set, with size \(m\). In the notation of that argument, \(\|d_M\|_2=O(q\sqrt m)\) by the degree cap just established. With \(\|d_R\|_2=O(q\sqrt r)\) and \(p=\Theta(1/q)\), the deleted-edge upper count is thus
\[
 O(\epsilon m q^5)+O(mr)+O(q^4\sqrt{mr}).
\]
The first term is the loss at an endpoint of an added edge, and the last two come from multiplying the bounds on \(\langle R,AMA\rangle\) and \(\langle RA,AM\rangle\) by \(q^2\). The original certificates number \(\Omega(mq^5)\), and each must use a deleted edge. Choosing first \(\epsilon\) and then \(c\) sufficiently small absorbs the first two terms. If \(m>0\), the remaining inequality gives \(m=O(r/q^2)\), and the assertion is immediate when \(m=0\). This concerns edits to the specified cone graph and places no structural restriction on an arbitrary \(F\)-free extremizer.

## Two expanded cross neighborhoods in one tangent fibre

In the tangent construction with the full old cone, allowing two pairing values per new label cannot increase the degree of multiple labels in the same vertical fibre. More precisely, let \(q\) be sufficiently large and odd, and fix \(z_0\) of norm one. Let \(d=(a,0,z_0)\) and \(e=(c,0,z_0)\) be distinct new labels. Suppose the old neighbors of \(d\) include all the cone vertices with \(B(d,-)\in I\), and likewise \(e\) with a set \(K\), where each of \(I,K\subseteq\mathbb F_q\) has at least two elements. Then there is a \(K_{4,4}\), whatever edges are placed within the new set. In particular this rules out merging two different antipodal pairs from the same pair of opposite vertical fibres by taking unions of their cross neighborhoods.

Choose two assignments \((\lambda_i,\mu_i)\in I\times K\), \(i=1,2\), with distinct nonzero differences. Such choices exist because the difference set of two two-element sets in an odd field has at least three elements. If it had only two, two distinct translates of a two-element set would coincide, impossible for a nonzero translation of odd order. Set \(b_i=(\lambda_i-\mu_i)/(a-c)\), so the \(b_i\) are nonzero and distinct. Normalize the last coordinate of an old point with nonzero second coordinate \(b\) as \(bw\), writing that point as \((bN(w),b,bw)\). Choose a nonzero trace-zero element \(\theta\in\mathbb F_{q^2}\). Then \(\Delta=\theta^2\) is nonsquare, and \(N(s+\theta t)=s^2-\Delta t^2\) for \(s,t\in\mathbb F_q\).

The cone points that meet assignment \(i\) are exactly those whose second coordinate is \(b_i\) and whose normalized coordinate is
\[
 w=z_0(s_i+\theta t),\qquad s_i=(a-\lambda_i/b_i)/2,
\]
as \(t\) varies. For each \(i\) we will select the two points with \(t=\pm u_i\) for a nonzero \(u_i\). An old vertex with second coordinate \(\beta\ne0\) and normalized coordinate \(z_0 s\) is adjacent to these two points precisely when
\[
 \beta b_i\bigl((s_i-s)^2-\Delta u_i^2\bigr)=1.
\tag{T.1}
\]
This uses the identity \(B((bN(w),b,bw),(\beta N(v),\beta,\beta v))=b\beta N(w-v)\) for cone points.

Choose \(s\in\mathbb F_q\) and define
\[
 s'=\frac{2(b_1s_1-b_2s_2)}{b_1-b_2}-s.
\]
Then
\[
 b_1\bigl((s_1-s)^2-(s_1-s')^2\bigr)
 =b_2\bigl((s_2-s)^2-(s_2-s')^2\bigr).
\]
Choose \(s\ne s'\) such that \(D_s=b_1(s_1-s)^2-b_2(s_2-s)^2\ne0\), excluding at most three values because \(b_1\ne b_2\). Now solve
\[
 \Delta(b_1u_1^2-b_2u_2^2)=D_s.
\]
The nondegenerate binary quadratic equation at a nonzero value has at least \(q-1\) solutions. Exclude the \(O(1)\) solutions with a zero coordinate or with either \((s_1-s)^2-\Delta u_1^2=0\) or \((s_1-s')^2-\Delta u_1^2=0\). For a remaining solution, (T.1) determines a nonzero \(\beta\) which works for both \(i\) at \(s\), and the displayed identity gives another such vertex at \(s'\). These two old columns are distinct and meet all four old rows, which are distinct since \(u_1,u_2\ne0\) and \(b_1\ne b_2\). No old column equals an old row because the required pairing is one and an old label pairs to zero with itself. The other two columns \(d,e\) meet all four rows by their assigned values. This proves the obstruction.

### Expansion across distinct last-coordinate directions

There is a stronger obstruction across independent last coordinates. Let \(d,e\) be tangent-plane labels with linearly independent last coordinates over \(\mathbb F_q\). With the full old cone present, suppose \(d\) accepts two distinct pairing values and \(e\) accepts one nonzero pairing value. Then there is already a \(K_{4,4}\). In particular no single label in the full tangent extension can be given a second complete pairing level while retaining all the original edges.

Write \(P=\langle d,e\rangle\). The projection of \(P\) onto the last coordinates is an isomorphism, so \(P\) is an anisotropic binary plane for \(Q\). Write \(W=P^\perp\), a hyperbolic binary plane. Choose two independent pairing assignments \((\lambda_1,\mu),(\lambda_2,\mu)\), using \(\mu\ne0\) and \(\lambda_1\ne\lambda_2\). In \(P\) they give two linearly independent points \(w_1,w_2\) solving the corresponding pairing equations. The old rows for assignment \(i\) have form \(w_i+y\) with \(y\in W\) and \(Q(y)=-Q(w_i)\ne0\).

For a point \(s\in P\setminus\{0\}\), choose \(p_W\in W\) with \(Q(p_W)=-Q(s)\), and use the old column \(p=s+p_W\). On assignment \(i\), adjacency to \(p\) imposes \(B(p_W,y)=1-B(s,w_i)\) on the hyperbola \(Q(y)=-Q(w_i)\). In hyperbolic coordinates, substituting one coordinate using the nonzero norm gives a quadratic with discriminant
\[
 f_i(s)=(1-B(s,w_i))^2-4Q(s)Q(w_i).
\]
Thus a nonzero square yields two distinct old rows adjacent to \(p\) in that assignment.

For sufficiently large odd fields choose \(s\) so that both \(f_i(s)\) are nonzero squares. Each \(f_i\) is an absolutely irreducible polynomial of degree two on \(P\). Indeed in a basis consisting of \(w_i\) and a perpendicular vector, the square term in the \(w_i\)-coordinate cancels, leaving a nonzero linear term in that coordinate and a nonzero quadratic term in the perpendicular coordinate. The two polynomials are nonproportional, by their constant term one and their independent linear parts \(-2B(-,w_i)\). Slice the plane by lines parallel to any direction where both quadratic parts are nonzero. Away from \(O(1)\) slices, the two one-variable quadratics are squarefree and have disjoint roots, since their discriminants and resultant are nonzero polynomials in the slice label. The single and product character sums, using the one-variable Weil bound, have total \(O(q^{3/2})\). Expanding the two square conditions gives \((1/4+o(1))q^2\) admissible labels.

Let \(v_0\in P\) be the unique point with \(B(v_0,w_i)=1\) for both \(i\). Also avoid \(s=0\), \(B(s,v_0)=0\), and \(B(s,v_0)=Q(v_0)\), excluding only \(O(q)\) labels. The affine line from \(p\) through \(v_0\) meets the old cone again at a point distinct from \(p\). Indeed its norm equation has nonzero linear coefficient \(B(p,v_0-p)=B(s,v_0)\) and nonzero quadratic coefficient \(Q(v_0-p)=Q(v_0)-B(s,v_0)\). Both \(p\) and \(v_0\) pair to one with the four selected rows, two from each of the disjoint assignment planes. The second old cone point therefore gives a second old column adjacent to all four. The two new columns \(d,e\) are adjacent to them by construction, which gives the required \(K_{4,4}\).

## Robust degree bound for an arbitrary extra vertex

Keep the old elliptic cone over an odd field and delete an arbitrary set \(R\) of old edges. Add a vertex with old neighborhood \(S\), without requiring its cross edges to have a bilinear form. For every fixed \(\epsilon>0\) there is \(c_\epsilon>0\) such that if \(|S|\ge (1+\epsilon)q^2\) and at most \(c_\epsilon q^4\) deleted old edges meet \(S\), then the graph contains \(F=K_{4,4}-M_2\), for all sufficiently large \(q\). Consequently deleting \(o(q^4)\) old edges, or deleting \(o(q^3)\) old vertices and keeping the surviving old edges, leaves a uniform upper bound \((1+o(1))q^2\) on the old degree of every added vertex in an \(F\)-free extension.

It suffices to take \(0<\epsilon<1/2\) and trim \(S\) to size \(\lceil(1+\epsilon)q^2\rceil\). Write \(t_x=|N_A(x)\cap S|\) for the degrees into \(S\) in the complete old graph \(A\). The cone spectral bound gives
\[
 \sum_x(t_x-\bar t)^2\le q^2|S|=O(q^4),\qquad
 \bar t=q^2|S|/|U_0|=(1+\epsilon+o(1))q .
\]
In particular all but \(O_\epsilon(q^2)\) old vertices \(a\) have \((1+\epsilon/2)q\le t_a\le2q\). For each such root, write \(S_a=N_A(a)\cap S\). In the norm-plane coordinates for \(N_A(a)\), two distinct unit circles intersect at most twice. Thus the graph induced by \(S_a\) has all pair codegrees at most two, and \(O(t_a^{3/2}+t_a)\) edges by counting wedges. For all but \(O_\epsilon(\sqrt q)\) choices \(b\in S_a\), at least \((1+\epsilon/4)q\) other elements of \(S_a\) are not adjacent to \(b\).

Use the old point-line incidence coordinates at the root edge \(ab\) from the local maximality argument. The remaining columns just selected give distinct affine lines avoiding the origin. If their number is \(t\), at least \(\binom t2(t-q-1)/3=\Omega_\epsilon(q^3)\) triples of lines are not concurrent even projectively, since each pair of lines determines a pencil containing at most \(q+1\) lines. For each such triple one of the lines meets the other two in distinct finite points. The two intersections give old rows \(x,y\) adjacent to \(b\) and to the indicated two lines each. They are distinct from the root \(a\) and from the four columns \(b\) and the three line labels. In particular the three selected line labels were chosen outside \(N_A(b)\), whereas both intersection rows are inside \(N_A(b)\). Together with \(a\) and the added vertex as the two full rows, this gives \(F\) before old-edge deletions. The count of these labelled certificates is \(\Omega_\epsilon(q^7)\).

Every required old edge in a certificate meets a column in \(S\). For a fixed deleted edge from the full row \(a\) to a column, at most \(O(q^3)\) certificates use that role, since the other three columns come from \(S_a\). For a fixed deleted edge from one of the intersection rows \(x\) to a column, there are \(O(q t_x^2)\) certificates: choose its other two column neighbors in \(S_x\), including \(b\) if it has not already been fixed. These three distinct columns have at most two common old neighbors, since the old graph avoids \(K_{3,3}\). Choose \(a\) from them and then the fourth column from \(S_a\). There are also at most \(O(q^4)\) certificates in this role, by choosing \(a\) first among the at most \(q+1\) common old neighbors of \(x\) and the fixed column, and then choosing three columns from \(S_a\).

Take a large constant \(T\). A row with \(t_x\le Tq\) costs at most \(O(T^2q^3)\) certificates per deleted edge. For the other rows, the variance inequality gives \(\sum_{x:t_x>Tq}t_x=O(q^3/T)\). Indeed for \(T\ge4\) each such \(t_x\) is at most \(4(t_x-\bar t)^2/(Tq)\). Hence the total loss from these large-degree rows is \(O(q^7/T)\), as there are at most \(t_x\) deleted edges from \(x\) to \(S\). First choose \(T\) large enough, then \(c_\epsilon\) small enough. The count of lost certificates is strictly below the original count, proving the claim.

For a deletion of a set \(X\) of \(o(q^3)\) vertices, represent the deletion by erasing all their old edges. The retained \(S\) is disjoint from \(X\), and after trimming it has size \(O(q^2)\). The old cone incidence bound gives
\[
 e_A(S,X)\le q^2 |S||X|/|U_0|+q\sqrt{|S||X|}=o(q^4).
\]
The same claim therefore applies to these deletions. It is local to each added neighborhood and imposes no pairing restriction on it.

**Second-order consequence.** At order \(q^3\), replace at most \(O(q^2)\) old labels by arbitrary vertices and allow \(o(q^4)\) further old-edge deletions. An \(F\)-free graph in this class has at most
\[
 \tfrac12 q^5+\tfrac12q^4+o(q^4)
\]
edges, with arbitrary edges into and among the replacements. In fact if \(r\) old vertices are deleted, the old edge count is at most \(e(U_0)-rq^2+O(q^3)\) by the cone spectral bound. There are \(t=q^2-q+1+r=O(q^2)\) replacement or extra vertices. The cross count is at most \(t(1+o(1))q^2\), since for each trimmed neighborhood the deleted old incidences cost \(o(q^4)\). The edges among these \(t\) vertices number \(O(t^{5/3})=o(q^4)\) by the unrestricted matching-deletion upper bound. Substitution gives the assertion. The tangent construction attains this second-order estimate within the specified class. It does not decide the strict inequality for this enlarged class.

## Strict comparison for arbitrary independent additions to the full cone

Over the odd fields of the tangent construction, retain the full old elliptic cone and add an independent set \(D\) of \(t=q^2-q+1\) vertices with arbitrary old neighborhoods. Among these graphs, every \(F=K_{4,4}-M_2\)-free graph is strictly sparser than the antipodal tangent \(J=K_{4,4}-e\)-free graph at the same order \(q^3\), for sufficiently large \(q\). This holds over the indicated fields with \(-3\) square. The same comparison permits any \(o(q^3)\) edges on \(D\). The proof uses an exact second-moment identity to show that old degree above the tangent value would require many large intersections with old scalar fibres.

Let \(S\) be the old neighborhood of one added vertex, write \(s=|S|\), and let \(s_u\) count its points in old scalar fibre \(u\). Write \(t_x=|N_A(x)\cap S|\), with \(A\) the original cone adjacency. The one-vertex argument above gives \(t_x\le q+1\) for every old root \(x\), whether or not other added vertices are present, since it uses only \(S\) and old edges.

For the cone adjacency, the subspace of vectors constant on scalar fibres acts by the complete graph on \(q^2+1\) directions. Its constant eigenvalue is \(q^2\), with eigenvalue \(-1\) off the constants. On the orthogonal complement of the fibre-constant subspace, every singular value is exactly \(q\). This follows from the multiplicative-character calculation above: on the affine chart, all nonconstant additive Fourier modes have Gauss sum of absolute value \(q\), and its constant mode and the infinity direction form a two-dimensional block with both singular values \(q\). In particular, writing \(N_0=(q^2+1)(q-1)\),
\[
 \begin{aligned}
 \sum_x t_x^2
 &=q^2\left(s-\frac{\sum_u s_u^2}{q-1}\right)
   +\frac{\sum_u s_u^2}{q-1}
   +(q^4-1)\frac{s^2}{N_0}\\
 &=q^2s+(q+1)\left(s^2-\sum_u s_u^2\right).
 \end{aligned}
\]
Since \(\sum_x t_x=q^2s\) and \(0\le t_x\le q+1\), it follows that
\[
 \sum_u s_u^2\ge s\left(s-\frac{q^3}{q+1}\right).
\tag{S.1}
\]

Index these quantities now by \(d\in D\). Put \(k_d=(|S_d|-q^3/(q+1))_+\). If \(k_d>0\), then \(|S_d|=\Omega(q^2)\), and Hölder applied to (S.1) gives
\[
 \sum_u s_{d,u}^4\ \ge\
 \frac{(\sum_u s_{d,u}^2)^3}{|S_d|^2}
 \ \ge\ |S_d|k_d^3.
\]
For each scalar fibre \(u\), any four of its vertices have at most three common neighbors in \(D\), since four give \(K_{4,4}\). Thus \(\sum_d\binom{s_{d,u}}4\le3\binom{q-1}4\). Summing the resulting fourth-power estimates over the \(q^2+1\) fibres gives \(\sum_{d,u}s_{d,u}^4=O(q^6)\), including \(O(q^4)\) from the linear binomial errors. Therefore \(\sum_d k_d^3=O(q^4)\) and \(\sum_d k_d=O(q^{8/3})\). The cross edge count is at most
\[
 t\frac{q^3}{q+1}+O(q^{8/3})
   = t(q^2-q)+O(q^{8/3}).
\]
The old edge count plus \(t(q^2-q)\) is precisely the undecorated tangent count. The antipodal construction adds \(N_0/2\) at the same order. Since \(q^{8/3}=o(q^3)\), this gives the strict comparison, even with \(o(q^3)\) internal edges among the added labels. There is still no reduction of unrestricted extremizers to this class.

### What an internal edge requires of the neighborhood slices

In the full-cone model with arbitrary added neighborhoods, suppose two added vertices \(d,e\) are adjacent. Let \(a,b\) be adjacent old vertices with \(a\in S_e\) and \(b\in S_d\). Write \(C=S_d\cap N_A(a)\) and \(R=S_e\cap N_A(b)\). If \(|C|+|R|\ge q+7\) and each has size greater than eight, let \(n_C,n_R\) be nonzero polar normals to their three-dimensional linear spans. Then
\[
 B(n_C,n_R)=0.
\tag{S.2}
\]
Moreover it is impossible that \(|C|=|R|=q+1\). This gives a constraint on internal edges even when the old-to-new neighborhoods are arbitrary.

The one-vertex pencil argument puts each of \(C,R\) on a circle or line in its old-neighborhood chart, so its linear span has dimension three. The affine directions of the two slices are \(P=\langle a,n_C\rangle^\perp\) and \(Q=\langle b,n_R\rangle^\perp\). With \(a\in R\), \(b\in C\), the pairing between \(a+x\in R\) and \(b+y\in C\) is \(1+B(x,y)\). If \(B\) on \(Q\times P\) were nondegenerate, orthogonality would match their projective directions bijectively. Points in \(R\setminus\{a\}\) give distinct projective directions in \(Q\), since the old cone meets an affine line avoiding zero in at most two points. The same holds in \(C\setminus\{b\}\). Thus the two direction sets give at least \(|R|+|C|-2-(q+1)\ge4\) disjoint matches. After fixing one match, at most two others reuse an endpoint across the sides, so another uses distinct labels. Along with the full root edge \(ab\), these two edges form an old domino between \(S_e\) and \(S_d\). That domino and the edge \(de\) give \(F\), because \(d\) is adjacent to every selected old column and \(e\) to every selected old row. The cross pairing is therefore degenerate. Equivalently the pairing from \(\langle a,n_C\rangle\) to \(\langle b,n_R\rangle\) is singular. Its displayed bases give a diagonal matrix with entries \(1,B(n_C,n_R)\), proving (S.2).

If \(|C|=|R|=q+1\), both slices are full circles in their charts. Their normals are nonisotropic, since the polar hyperplane of an isotropic point meets the old cone in only its own scalar fibre. Also \(B(a,n_C)\ne0\) and \(B(b,n_R)\ne0\): in an old-neighborhood chart the coefficient of the norm term in the span equation is precisely this pairing, up to scaling, and a zero coefficient would put the slice on a line of at most \(q\) points. Thus \(a+\langle n_C\rangle\) contains a second old point \(a'\), and \(b+\langle n_R\rangle\) contains a second old point \(b'\). Equation (S.2) gives \(a'\in R\) and \(b'\in C\), since they meet the chart and span equations and the slices are full. The row \(a'\) meets all of \(C\), and the column \(b'\) meets all of \(R\). Taking one edge from each, with distinct endpoints and avoiding \(a,b\), again gives the forbidden domino. Both stars have enough choices to avoid reusing a label across the two sides.

For example, let \(E_d=\{x: |S_d\cap N_A(x)|<q+1\}\). For an internal edge \(de\), there are no old edges from \(S_e\setminus E_d\) to \(S_d\setminus E_e\). Every row on the former side has exactly \(q+1\) neighbors in \(S_d\), whereas each column in \(S_d\cap E_e\) has at most \(q\) neighbors in \(S_e\). It follows that
\[
 |S_e\cap E_d|+|S_d\cap E_e|\ge |S_e|.
\]
If a subcollection of added labels has \(|S_d|\ge c q^2\) and \(|E_d|\le C q^2\) for fixed \(c,C>0\), it spans only \(O_{c,C}(|D|)\) internal edges. Assign an edge to an endpoint whose exceptional set contains at least \(cq^2/2\) neighbors of the other label. Each endpoint can receive only \(O_{c,C}(1)\) assignments by counting four-sets in its exceptional set and using \(K_{4,4}\)-avoidance. No bound of this strength on the exceptional sets is established for arbitrary added neighborhoods.

### Strict comparison after a small number of old-label deletions

There is a small absolute \(c>0\) for which the same strict comparison with the antipodal tangent construction holds if at most \(r\le c q\) old labels are deleted, all surviving old edges are kept, and the added vertices have arbitrary old neighborhoods and \(o(q^3)\) internal edges. The order is still \(q^3\), so there are \(D_0+r\) added vertices. The essential step is that every retained old root still has at most \(q+1\) neighbors in the old neighborhood of any one added vertex.

Here is the pencil argument with deleted points. In the incidence coordinates at a retained old edge \(ab\), at most \(r\) affine points represent deleted old rows. Suppose a set of \(m\) lines allows no one line with two distinct finite intersections on other lines outside these deleted points. If the family is not a projective pencil, its maximum concurrency is at most \(r+2\), since a line outside a larger pencil would meet at least two of its lines at allowed finite points. Let \(B\) be the line-by-deleted-point incidence matrix and \(d_i\) its row sums. Group the lines by their common point at infinity, and separately group them by their allowed finite intersection point, putting a singleton in the latter partition if there is no such point. Let \(P_1,P_2\) be the two block matrices whose entries are one within a group and zero across groups. Every distinct pair intersects exactly once in the projective plane, so
\[
 BB^{\mathsf T}=J_m-P_1-P_2+\operatorname{diag}(d_i+1),
\]
where \(J_m\) is the all-ones matrix. If \(m\ge4(r+2)\), then each line meets at least \(m/2\) others at deleted points. Each deleted point contains at most \(r+1\) other lines, giving \(d_i\ge m/(2(r+1))\). Write \(D=\operatorname{diag}(d_i+1)\). The positive semidefinite matrix \(D^{-1/2}(P_1+P_2)D^{-1/2}\) has trace at most \(4(r+1)\). On its eigenspaces of eigenvalue less than one, the scaled Gram matrix \(D^{-1/2}BB^{\mathsf T}D^{-1/2}\) is positive definite as a quadratic form, since the scaled \(J_m\) is positive semidefinite. Thus \(r\ge\operatorname{rank}(B)\ge m-4(r+1)\). This proves \(m=O(r+1)\) in the nonpencil case, including \(m<4(r+2)\). The two allowed finite intersections would give the matching deletion as before if the selected columns outside the full root \(b\) avoid \(N_A(b)\).

For a retained root \(a\) and an added old neighborhood \(S\), put \(S_a=N_A(a)\cap S\) and suppose \(|S_a|>q+1\). For \(b\in S_a\), discard \(b\) and the unit circle \(C_b\) of neighbors of \(b\) in the chart of \(N_A(a)\). If the remaining family has more than the bound \(K=O(r+1)\), it is a pencil by the preceding argument. Thus \(S_a\subset C_b\cup D_b\) where \(D_b\) is a line or circle through \(b\). Take an integer \(K\ge3\) valid for the bound. By choosing \(c\) small we have \(K<q/3\) for large \(q\). At most one label \(b\) fails the \(>K\) test, since two failing unit circles would share at least \(|S_a|-2K-2>2\) points. The component pairs \(\{C_b,D_b\}\) for all passing \(b\) are pairwise intersecting, since four distinct components could cover at most eight common points of two pairs of components. They must share a common component \(D\): a pairwise intersecting family of two-element sets either shares an element or uses only three elements, while the unit circles \(C_b\) are distinct. Every passing \(b\) is on \(D\) except potentially one whose unit circle is \(D\). But such a center would itself fail the test, since all but at most two points of \(S_a\) already lie on \(D\).

Consequently \(|S_a|>q+1\) requires \(S_a\) to be a full circle of \(q+1\) points with a single additional point \(b_0\). Its unit circle must be that full circle, as \(b_0\) fails the test and two distinct circles meet at most twice. Choose \(b_1\) on the circle as the full column. In the incidence coordinates at \(a,b_1\), the remaining points of the circle give a pencil through the row represented by \(b_0\). The line representing the column \(b_0\) does not go through that row. It meets all but at most one of the pencil lines in distinct finite points. Excluding the at most two extra columns adjacent to \(b_1\) and the at most \(r\) deleted row intersections still leaves two choices. They give the same matching-deletion witness as in the full-cone argument, a contradiction. This proves the exact bound \(q+1\) on every retained slice.

For \(d\in D\), write \(s=|S_d|\), \(k_d=(s-q^3/(q+1))_+\), and \(M_d=\sum_u s_{d,u}^2\). Apply the exact cone identity to \(S_d\) on all old labels, including the deleted set \(X\), where the large slices are counted as an error. It gives
\[
 M_d+\frac{1}{q+1}\sum_{x\in X}|N_A(x)\cap S_d|^2\ge s k_d
\]
whenever \(k_d>0\). Also \(s=O(q^2)\) because the retained slices are at most \(q+1\), the \(r\) omitted slices are at most \(q^2\), and their total is \(q^2s\). If \(M_d\ge s k_d/2\), the earlier scalar-fibre fourth-moment count bounds the sum of \(k_d\) over these labels by \(O(q^{8/3})\). For the others use \(s\ge q^2/2\) and sum the displayed error contributions. For any fixed omitted old root \(x\), counting four-sets in \(N_A(x)\) gives \(\sum_d |N_A(x)\cap S_d|^4=O(q^8)\) by \(K_{4,4}\)-avoidance. Thus \(\sum_d |N_A(x)\cap S_d|^2=O(q^5)\) by Cauchy-Schwarz, and the total remaining excess is \(O(rq^2)\). The resulting cross excess above \((D_0+r)(q^2-q)\) is \(O(q^{8/3}+rq^2)\). The implied constant is absolute when \(r\le q\). Relative to the full-cone tangent count, the change in old edges and the leading cross term is \(-qr+e_A(X)=O(q^2)\). With \(c\) sufficiently small the excess is less than the antipodal gain \(N_0/2\), even after the \(o(q^3)\) internal edges are counted. This proves the strict comparison.

The strict comparison for \(r\le c q\) also holds throughout the order interval \(|U_0|-c q\le n\le |U_0|+q(q+1)\). When \(n\ge |U_0|\), the comparator uses exactly \(n-|U_0|\) tangent labels and the same old antipodal matching. The cross and omitted-root estimates are uniform for \(O(q^2)\) added vertices. When \(n<|U_0|\), delete \(|U_0|-n\) vertices from the old antipodally decorated cone to obtain a \(J\)-free comparator with at least \(e(U_0)-q^2(|U_0|-n)+|U_0|/2-O(q)\) edges. In the upper count write \(t=n-|U_0|+r\). Its difference from \(e(U_0)-q^2(|U_0|-n)\) is at most \(e_A(X)-qt+O(q^{8/3}+rq^2)+o(q^3)\), below the antipodal gain when \(c\) is small.

## Strict comparison for a retained cone with arbitrary edges on the added set

Let \(F=K_{4,4}-M_2\), \(J=K_{4,4}-e\), and let \(U_0\) be the full nonzero elliptic cone with adjacency \(B=1\). There is an absolute \(c>0\) such that the following holds for all sufficiently large odd \(q\) with \(-3\) square. At order \(q^3\), keep the cone after deleting any \(X\subset U_0\), \(|X|=r\le cq^2\), then add \(D_0+r\) new vertices with arbitrary cross neighborhoods and arbitrary edges among them. Every \(F\)-free graph in this class has fewer edges than the antipodally decorated tangent \(J\)-free graph. The surviving old graph is the induced cone graph. This is a comparison within the specified class.

### Large slices in the retained cone

Use \(A\) for the original cone adjacency. Set \(B_X=\{b\in U_0:|N_A(b)\cap X|>\eta q\}\) for a small fixed \(\eta>0\). Choose \(c\) small compared with \(\eta\). The spectral bound gives \(|B_X|=O_\eta(r)\): the mean removed degree is at most \((c+o(1))q\), and its total squared deviation is at most \(q^2r\).

For any new vertex with old neighborhood \(S\), write \(S_a=S\cap N_A(a)\). If \(a\) is retained, \(|S_a|\ge q/2\), and at least five points of \(S_a\) lie outside \(B_X\), then \(S_a\) lies in a line or circle in the chart of \(N_A(a)\). In particular its affine span has dimension two. To prove this, at an old edge \(ab\) with \(b\in S_a\setminus B_X\), the point-line incidence coordinates have at most \(\eta q\) deleted row points, since those rows are old neighbors of \(b\). Take \(K=O(\eta q+1)\) from the deleted-point pencil bound above. After removing \(b\) and its unit circle \(C_b\), more than \(K\) remaining columns force a pencil, giving \(S_a\subseteq C_b\cup L_b\) for a circle or line \(L_b\) through \(b\). Choose \(\eta\) so that \(K<q/8\). At most one \(b\) fails the test, because two failing unit circles would have intersection of size at least \(|S_a|-2K-2>2\). For the at least four passing choices the component pairs must pairwise intersect, since two disjoint pairs of circles or lines cover at most eight common points. An intersecting family of pairs with no common element uses only three elements, whereas the \(C_b\) are distinct. Thus there is a common component \(L\), and all but at most two points of \(S_a\) belong to it. It is no passing \(C_b\), since such a \(b\) would have failed the test when all but at most two points lie on its unit circle. Therefore the passing choices lie on \(L\).

If there is a point \(z\in S_a\setminus L\), root the incidence coordinates at a passing \(b_1\) on \(L\). The lines from the other points of \(L\) form a projective pencil, and the line of \(z\) is outside that pencil. Its intersections with the pencil lines are distinct. Exclude at most one intersection at infinity, at most two lines from points on \(C_{b_1}\), and at most \(\eta q\) intersections at deleted rows. Two intersections remain. They give the matching-deletion witness with full columns \(b_1,z\). Each intersection row sees \(z\), hence differs from \(z\), and differs from the two other columns because those columns are outside \(N_A(b_1)\). The incidence lines avoid the origin representing \(a\). This proves the slice assertion. A circle or line in the chart is a section of \(B(a,-)=1\) by an affine two-plane in the ambient four-space.

### Exact hyperplane containment for large new neighborhoods

Fix a sufficiently small absolute \(\epsilon>0\) and set \(\rho=8\epsilon\). Consider \(S\) with \(|S|\ge(1-\epsilon)q^2\) and \(|S\cap B_X|\le q^2/10\). The robust one-vertex estimate gives \(|S|\le(1+o(1))q^2\) uniformly, since \(r=O(q^2)=o(q^3)\). All but \(O_\epsilon(q^2)\) roots are retained and have \(|S_a|\ge(1-2\epsilon)q\) and \(|S_a\setminus B_X|\ge q/2\), by the mean and variance estimates for \(A\) applied to \(S\) and \(S\setminus B_X\). Call these roots regular. Their slices span planes by the preceding assertion.

If an affine hyperplane \(H\) avoids zero and \(|S\setminus H|\ge\rho q^2\), then \(|S\cap H|<(1+\rho/2)q+1\) for large \(q\). Otherwise choose \(T\subseteq S\cap H\) of size \(\lceil(1+\rho/2)q\rceil\). All but \(O_\rho(q^2)\) old roots meet \(S\setminus H\), again by the cone variance estimate. At a regular such root, three neighbors in \(T\) would force the whole slice plane into \(H\), since three distinct points of the old cone in \(B(a,-)=1\) are noncollinear. It would follow that the slice misses \(S\setminus H\). Thus \(t_a=|N_A(a)\cap T|\le2\) outside a set \(E\) of \(O_{\epsilon,\rho}(q^2)\) roots. The old cone is \(K_{3,3}\)-free, so \(\sum_a\binom{t_a}{3}\le2\binom{|T|}{3}\), and \(\sum_a t_a=q^2|T|\). Therefore \(\sum_a t_a^3=O(q^3)\) and \(\sum_{a\in E}t_a^2=O_{\epsilon,\rho}(q^{8/3})\). But \(H\) contains at most one member of each scalar fibre. Every two points of \(T\) have \(q+1\) common old neighbors. Consequently
\[
 (q+1)|T|(|T|-1)=\sum_a t_a(t_a-1)\le q^2|T|+O_{\epsilon,\rho}(q^{8/3}),
\]
which is impossible since the difference of the leading terms is of order \(\rho q^3\).

Now take a regular slice with affine span \(P\), of dimension two. The \(q+1\) hyperplanes through \(P\) partition the space outside \(P\). Exactly one of them, \(H_0\), contains zero. If \(|S\setminus H_0|\ge\rho q^2\), another hyperplane contains at least \(\rho q\) points of \(S\setminus P\), in addition to the slice of size at least \((1-2\epsilon)q\). The preceding bound forces \(|S\setminus H|<\rho q^2\) for that hyperplane. If \(|S\setminus H_0|<\rho q^2\) we already have such a hyperplane. Thus in all cases there is a hyperplane \(H\) with \(|S\setminus H|<\rho q^2\).

In fact \(S\subseteq H\). Suppose \(z\in S\setminus H\), and put \(W=(S\cap H)\setminus B_X\), of size at least \((9/10-\epsilon-\rho)q^2\). At most one \(w\in W\) is proportional to \(z\), and every other \(w\in W\) has \(q+1\) common old neighbors with \(z\). Hence the sum of \(|N_A(a)\cap W|\) over \(a\in N_A(z)\) is at least \((|W|-1)(q+1)\). For each such \(a\), the different hyperplanes \(H,B(a,-)=1\) share at most an affine two-plane. A plane cannot be wholly on the elliptic cone, so \(|N_A(a)\cap W|\le2q\). A positive absolute fraction of the \(q^2\) roots in \(N_A(z)\) therefore have at least \(q/2\) neighbors in \(W\). Take \(c\) small enough that one is retained. Its slice is planar, contains at least three points of \(W\), and also contains \(z\). The three points span its plane within \(H\), a contradiction. This proves exact containment.

### Counting edges using the hyperplanes

Call a new vertex low if its old degree is less than \((1-\epsilon)q^2\). Call a high vertex exceptional if it fails the \(B_X\) condition or is assigned a hyperplane through zero. There are \(O_\eta(1)\) high vertices failing the \(B_X\) condition, by counting their four-subsets in \(B_X\) and using \(K_{4,4}\)-avoidance. A hyperplane through zero supports at most \(q+1\) old scalar directions, by the plane section bound for the elliptic quadric. A high neighborhood in these directions has \(\sum_u s_u^4=\Omega(q^5)\) by Hölder. Counting four-sets in each old scalar fibre yields \(\sum_{d,u}s_{d,u}^4=O(q^6)\) as above. Thus there are \(O(q)\) exceptional high vertices in total.

Every other high vertex has \(S\subseteq N_0(v)=\{w\in U_0:B(v,w)=1\}\) for a nonzero representative \(v\), and misses at most \(\epsilon q^2\) points of \(N_0(v)\). If \(v\) is isotropic, then \(v\in X\): otherwise its retained slice contains all of \(S\) and is planar by the local assertion, which bounds it by \(q+1\). At most three high vertices share a representative, even if different choices of representative were possible. Four with the same choice would share at least \(|N_0(v)|-4\epsilon q^2\) old neighbors.

For an internal edge between two nonexceptional high vertices with representatives \(v,w\), the following are the only possibilities:
- \(v,w\) are both nonisotropic and \(w=v/Q(v)\).
- At least one representative is isotropic and \(B(v,w)=1\).

For nonisotropic representatives, use the earlier robust domino and secant certificates. They survive after omitting the at most \(2\epsilon q^2\) points missing from the two representative neighborhoods, for small enough \(\epsilon\). The proof also applies to coincident nonisotropic representatives. In the case \(B(v,w)=1\) their perpendicular spaces have nondegenerate pairing even if they coincide, and any two old secant endpoints on opposite sides are distinct since they pair to one. The domino certificate for \(B(v,w)\ne1\) extends to isotropic representatives as follows. Remove the representatives from the old witness sets when they are isotropic. A remaining old label proportional to a representative has zero common neighbors with it, and distinct directions still give at most \(2q\) by the affine-plane bound. The regularity test \(B(v,a)\notin\{0,Q(v)\}\) gives a hyperbolic span even when \(Q(v)=0\), and the same nonzero-norm calculation gives \(q+1\) common old neighbors. For independent representatives only \(O(q)\) vertices fail the tests, by imposing a second affine equation. For proportional representatives, the pairing value in each test is a nonzero scalar, and the excluded reciprocal-norm case is the only possible failure. This case cannot arise for isotropic representatives. The regular-link, four-cycle and deletion arguments now apply with these common-neighborhood estimates. In particular the direction of the line cut out by the three constraints still lies in the anisotropic complement of the hyperbolic span. This forbids all the asserted \(B(v,w)\ne1\) pairs.

For an isotropic representative \(x\), any one high nonexceptional vertex with representative \(y\) and \(B(x,y)=1\) has at most one neighbor with representative \(x\). Suppose it has two, \(d_1,d_2\), and put \(U=S_{d_1}\cap S_{d_2}\), \(Z=S_y\), where \(S_y\) denotes the actual neighborhood of the vertex represented by \(y\). The old bipartite link between \(N_0(x)\) and \(N_0(y)\), omitting \(x,y\) as old labels if isotropic, has \((1+o(1))q^3\) edges and maximum degree at most \(2q\), by the same regularity test for these independent representatives. Removing the omitted points in the actual sets \(U,Z\) costs at most \(6\epsilon q^3+O(q^2)\). Its remaining link therefore contains a nonempty subgraph of minimum degree \(\Omega(q)\), by iteratively deleting vertices of degree below a sufficiently small multiple of \(q\). In it choose a column \(b\in U\), two distinct neighbors \(a_1,a_2\in Z\), and one further neighbor \(b_i\in U\) of each \(a_i\), taking all five old labels distinct. The minimum degree makes these choices possible even if \(U,Z\) overlap. The rows \(d_1,d_2,a_1,a_2\) and columns consisting of the vertex represented by \(y\) and \(b,b_1,b_2\) give \(F\): the two new rows are full and each old row sees the new column, \(b\), and its own \(b_i\). This proves the at-most-one assertion.

Write \(\beta=q^2-q\). Among high nonexceptional nonisotropic vertices, the internal edges number \(O(|D|)\): the reciprocal map is an involution and its groups have size at most three. Edges from these vertices to high nonexceptional isotropic vertices are bounded, for each nonisotropic vertex \(d\), by \(|X\cap N_0(v_d)|\), using the at-most-one assertion. This cost cancels against its missing cross edges, since \(|S_d|\le\beta-|X\cap N_0(v_d)|\). Internal edges between isotropic groups cost at most \(3e_A(X)\), by the same assertion, and the isotropic groups have total cross excess over \(\beta\) at most \(3rq\).

An exceptional high vertex has cross excess \(o(q^2)\) uniformly by the robust one-vertex estimate. Their total cross excess is \(o(q^3)\). The internal edges incident to them number \(O(q^{5/2})\). Indeed for any \(b\) designated vertices among \(t=|D|=O(q^2)\) added vertices, counting four-sets in the designated neighborhood gives \(O(b t^{3/4}+t)\) edges meeting them. The same bound for the \(b\) low vertices is absorbed by their cross deficit \((\epsilon q^2-q)b\) below \(\beta b\), up to \(O(q^2)\). These counts include any edges to the other classes.

Combining the counts, the edge excess over \(e_0=e_A(U_0)+D_0\beta\) is at most
\[
 -qr+e_A(X)+3rq+3e_A(X)+o(q^3).
\]
The first two terms account for the retained old graph and the change from \(D_0\) to \(D_0+r\) added vertices. The cone estimate \(e_A(X)\le q^2r^2/(2|U_0|)+qr/2\) bounds the whole excess by \(O((c+c^2)q^3)+o(q^3)\), with an absolute constant on the displayed main terms. Choose \(c\) sufficiently small. The antipodal tangent graph has \(e_0+|U_0|/2\) edges and avoids \(J\). This proves the comparison. A structural reduction from unrestricted extremizers to a retained cone is still open.

## Pair merging and other bounded quotients of a retained cone

Let \(U_0\) be the full elliptic cone with \(B=1\). Fix a block size bound \(b\ge2\). Remove \(r\) old vertices and \(L\) further old edges, partition the surviving vertices into blocks of size at most \(b\), and join two distinct blocks whenever at least one surviving edge joins them. There are constants \(c_b,C_b>0\) such that, for all large \(q\), if \(r\le c_bq^3\) and \(L\le c_bq^5\) and the quotient is \(J=K_{4,4}-e\)-free, then at most \(C_b(q+L/q^2)\) blocks are nonsingletons. In particular deleting \(o(q^3)\) vertices and \(o(q^5)\) edges before such a quotient cannot improve the leading \(1/2\) coefficient. This applies to arbitrary disjoint pairs, including partial additive or antipodal identifications. The old graph throughout the proof is the original cone adjacency \(A\).

**Choosing two blocks.** Take a small fixed \(\eta>0\), and discard blocks containing a vertex incident with more than \(\eta q^2\) of the \(L\) deleted edges. There are at most \(2L/(\eta q^2)\) discarded blocks. In each remaining nonsingleton block select two representatives. Let their union be \(P\), of size \(2M\). We prove the existence of \(J\) when \(M>C_b'q\) for a sufficiently large constant. Say that a pair of chosen blocks is eligible if the scalar directions of the two representatives of one block are disjoint from the directions of the two representatives of the other. Since each direction contains \(q-1\) old points, all but \(O(qM)\) block pairs are eligible.

For an eligible pair with representatives \(x_0,x_1\) and \(y_0,y_1\), form the four old sets \(I_{ij}=N_A(x_i)\cap N_A(y_j)\), where \(i,j\in\{0,1\}\). Each has size \(q+1\), since its defining points span a hyperbolic plane. Any two sets share at most two points, by \(K_{3,3}\)-avoidance. Ignore points in multiple sets or in either representative block. For every remaining point keep its type \(ij\) and its two defining edges to the representatives. We will use a pair for which removing unavailable points and defining edges loses at most a small multiple of \(q\).

Let \(k_u=|N_A(u)\cap P|\), of mean \(\mu=q^2|P|/|U_0|=O(M/q)\) and total squared deviation at most \(2q^2M\). Let \(X\) be the removed old vertices. Let \(\ell(u)\) count deleted old edges incident to \(u\), and \(\ell_P(u)\) count such edges to \(P\). Summing over all eligible pairs, the number of lost points is bounded by \(\sum_{u\in X} k_u^2\) and the number of lost defining edges by \(\sum_u\ell_P(u)k_u\). We have
\[
 \sum_{u\in X} k_u^2=O(\mu^2r+q^2M),\qquad
 \sum_u\ell_P(u)k_u=O(\eta q^2M\mu+q^2M).
\]
For the second estimate use \(2\mu\sum_u\ell_P(u)\) at \(k_u\le2\mu\) and \(k_u^2\le4(k_u-\mu)^2\) at larger degrees. The bounds use only the original cone variance and the chosen representatives' loss threshold.

Also let \(w(u)\) count retained old vertices \(f\) such that \(u\) sees \(f\) and another vertex of the block of \(f\) in \(A\). Then \(w(u)\le q^2\) and \(\sum_u w(u)=O_b(q^4)\), by counting ordered within-block pairs and their at most \(q+1\) common old neighbors. Put \(W(u)=\ell(u)+w(u)\). The summed weight of the four sets over all eligible pairs is bounded by
\[
 \sum_u W(u)k_u^2=O_b\bigl(\mu^2(L+q^4)+q^4M\bigr).
\]
Use \(k_u^2\le2\mu^2+2(k_u-\mu)^2\) and \(W(u)\le2q^2\). There are \(\Omega(M^2)\) eligible pairs. After averaging, the sum of lost points and defining edges divided by \(q\), plus the weight divided by \(q^3\), is \(O_b(c_b+\eta+q/M+1/q)\). Choose \(\eta,c_b\) sufficiently small and \(C_b'\) sufficiently large. Thus for one eligible pair the surviving typed set \(I\) has size at least \(3.9q\), and \(\sum_{u\in I}W(u)\) is an arbitrarily small absolute multiple of \(q^3\).

**Finding the two other rows.** Write \(t_f=|N_A(f)\cap I|\). Outside the four representatives \(t_f\le8\), using at most two old common neighbors of any three distinct old labels for each type. Each scalar direction meets each type at most once, so only \(O(q)\) pairs of points of \(I\) are proportional. With \(s=|I|\in[3.9q,4q+O(1)]\), the exact first and second factorial moments give
\[
 \sum_f t_f(t_f-4)=(q+1)(s(s-1)-O(q))-3q^2s
                 = \bigl((s/q)(s/q-3)+o(1)\bigr)q^3.
\]
The four representatives contribute \(O(q^2)\). Other terms are nonpositive at \(t_f\le4\) and at most 32 at \(t_f\le8\). Thus there are \(\Omega(q^3)\) possible roots \(f\) with \(t_f\ge5\).

Exclude the removed vertices, the two representative blocks, all blocks touching \(I\), and every vertex incident to a deleted edge into \(I\). Call their union \(Z\). We have \(|Z|\le r+O_b(q)+\sum_{u\in I}\ell(u)\). Also exclude roots \(f\) having a common \(I\)-neighbor with a different vertex of their block, at cost at most \(\sum_{u\in I} w(u)\). Exclude roots \(f\) seeing two distinct \(I\) points of the same block, at cost \(O_b(q^2)\), by counting these \(O_b(q)\) pairs and their common old neighbors. Finally exclude roots \(f\notin Z\) for which some triple in \(I\) is adjacent to both \(f\) and a vertex \(d\in Z\) other than the four representatives. This costs at most \(56|Z|\), since \(t_d\le8\) and a triple of old points has at most two common old vertices. The small choices of constants above ensure some root \(f\) remains.

Its at least five neighbors in \(I\) include two points \(p,q'\) of opposite types, meaning that their type labels differ in both binary coordinates. Otherwise the types would be confined to at most two types sharing a coordinate, contributing at most four points. In the chart of \(N_A(f)\), the points belonging to either branch \(x_i\) lie on a single norm circle. Neither branch can support more than two chart points on a line. Thus a third point \(v\) among the at least five can be chosen noncollinear with \(p,q'\) in that chart. The three chart points determine a unique circle of nonzero radius. It is the common-neighbor slice of \(f\) and a second old cone vertex \(d\): in coordinates \(f=(1,0,0)\), the equation for the old vertex \((N(z)/a,1/a,z/a)\) is \(N(w-z)=a\) on chart points \(w\). In particular the circle center and radius uniquely specify \(d\). The opposite types rule out all four representatives as \(d\). Hence \(d\notin Z\). It is in a different block from \(f\), since they share an \(I\)-neighbor. Take one further \(I\)-neighbor of \(f\) as a fourth column. The four column blocks are distinct and differ from the row blocks. Use the two representative blocks and \(f\)'s block as full rows, and \(d\)'s block as the row seeing the three columns \(p,q',v\). All defining edges and all required old incidences survive. This gives \(J\) in the quotient and proves the obstruction.

## Additive translation quotients of the characteristic-two projective norm graph

Let \(q\) be even, \(K=\mathbb F_{q^2}\), and \(N:K\to\mathbb F_q\) its norm. The projective norm graph has vertices \((A,a)\in K\times\mathbb F_q^\times\), and edges when \(N(A+B)=ab\). Given a nontrivial additive subgroup \(H\subset K\), identify vertices \((A,a)\) and \((A+h,a)\) for all \(h\in H\), keeping an edge between distinct quotient vertices if any original representatives were adjacent. All such quotients contain \(K_{4,4}\) for sufficiently large \(q\), uniformly over \(H\).

**An explicit witness.** Scale by a nonzero element of \(H\) to put \(1\in H\), which scales the height \(a\) by the corresponding square root of the norm. Choose coordinates \(K=\mathbb F_q+\theta\mathbb F_q\) with \(\operatorname{Tr}_{K/\mathbb F_q}(\theta)=1\), \(N(\theta)=\nu\), and \(Q(x,y)=x^2+xy+\nu y^2\). Set \(u=\nu t\), \(k=1+1/t\), with \(t\notin\{0,1\}\). Use three rows \(((0,0),1),((s,0),1),((0,t),1)\), and the fourth row \(( (u/k,(s+1)/k),1+1/k^2 )\). The four columns have center
\[
 B_{y,\sigma}=(u+\sigma d_y,y),\qquad d_y=(1+t+y)/t,\qquad
 y\in\{s,s+1\},\quad \sigma\in\{0,1\},
\]
and height \(Q(B_{y,\sigma})\). In representatives, the first row sees each column at zero shift. The second row sees it by shifting its first coordinate by \(y+s\), and the third by \(\sigma\). These are shifts by 0 or 1, using \(Q(B+(v,w))+Q(B)=Q(v,w)+B_{\mathrm{pol}}(B,(v,w))\), where \(B_{\mathrm{pol}}((x,y),(v,w))=xw+yv\).

For the fourth row put \(V=k(u,s+1)\) and \(\lambda=1/k^2\), so its center is \(\lambda V\) and height \(1+\lambda\). The affine function \(B_{\mathrm{pol}}(-,V)+Q(u,s+1)\) agrees with \(Q\) on three columns, namely both at \(y=s\) and the unshifted one at \(y=s+1\). This follows by subtracting the values at the two points with \(y=s\) and then those at \(x=u\). The coefficient of \(x\) is \(k(s+1)=d_s+s\), and that of \(y\) is \(ku=u+\nu\). The constant then follows by evaluation at \((u,s+1)\). Since \(Q(\lambda V)=\lambda Q(u,s+1)\), the fourth row sees those three columns without shifting. On the last column the residual \(Q+B_{\mathrm{pol}}(-,V)+Q(u,s+1)\) is \(kd_{s+1}\). Multiplying by \(\lambda\) gives the same value as the norm change upon shifting the fourth row by 1, namely \(s+(s+1)/k=d_{s+1}/k\). Thus this row also sees the last column.

For \(H=\{0,1\}\), it suffices that \(s\notin\{0,1,t,t+1\}\). The two column centers at each \(y\) have difference \(d_y\notin\{0,1\}\), and columns of different \(y\) are in different orbits. The first three rows are distinct and none shares a column orbit because their second coordinates are \(0,0,t\). The fourth has height other than 1, and cannot share an orbit with a column it sees, since adjacency of two original lifts in the same orbit requires the square of the height to be 1.

For general \(2\le |H|<q\) we may assume \(|H|\le q/2\). Pick \(t\) such that \((0,t)\notin H\), excluding \(0,1\) and the \(O(1)\) roots of \(\nu(t+1)+k^2=0\) and \(\nu+k/t=0\). Pick \(s\) with \((s,0),(s,t)\notin H\), and exclude \(0,1,t,t+1\). If \((0,t)\) lies in the coset \((\mathbb F_q,0)+H\), the two forbidden sets of \(s\)'s occupy two distinct cosets of \(H\cap\mathbb F_q\), so their total size is at most \(|H|\). Otherwise just one set is present. We may further exclude \(O(1)\) values so the four column heights are distinct and all avoid \(0,1,1+1/k^2\). Indeed the unshifted heights at \(y\) are \(U(y)=u^2+uy+\nu y^2\), and the shifted ones are \(U(y)+\phi(y)\) with \(\phi(y)=(k/t)(y^2+ty+1+t)\). The differences between the two unshifted heights and between the two shifted heights are respectively \(\nu(t+1)\) and \(\nu(t+1)+k^2\). Every shifted/unshifted difference is a nonconstant quadratic, and both kinds of heights are nonconstant in \(s\). The exclusions on \(t\) and \(|H|\le q/2\) make the choices possible. This verifies eight distinct quotient vertices.

**Larger subgroups.** Put \(h=|H|\ge q\). For a coset \(C\) let \(m_{C,v}\) count its points of norm \(v\). Then
\[
 \sum_{C,v}m_{C,v}^2=q^2+(h-1)q,
\]
since for any nonzero shift \(e\in H\), \(N(A+e)=N(A)\) is a nonconstant affine-linear equation with \(q\) solutions. The number of occupied coset/norm boxes at nonzero norms is at least \((q^2-1)^2/[q^2+(h-1)q]\) by Cauchy–Schwarz. For each quotient vertex this is its degree up to a possible loop, by translating the cosets by its center and dividing the norms by its height. The order is \(q^2(q-1)/h\), so the edge density is bounded below by a positive constant, and the order tends to infinity even at \(h=q^2\). The Kővári–Sós–Turán bound gives \(K_{4,4}\) for large \(q\).

The [finite check](scripts/check_additive_norm_quotient.py) verifies the displayed witness for \(H=\{0,1\}\) at \(q=8,16,32\).

### Five-block dependencies rule out arbitrary one-bit height restrictions

For the three-norm-level cap and the trace-polar pairing above, the one-bit obstruction holds for **every** binary function \(f\) on the cap, over all sufficiently large \(q=2^m\) with \(m\) odd. In fact at least one fifth of the noncentral four-label blocks have even \(f\)-sum. The per-direction compatibility count in the previous one-bit argument then finds \(K_{4,4}\). This resolves the arbitrary binary-coloring case for this pairing.

Write \(Q=|K|=q^2\) and \(C=\{\gamma\in E:N(\gamma)=1\}\). Choose one distinguished level \(c^2\in\mathbb F_4^\times\) and write the other levels \(a^2,b^2\), with \(a,b,c\in\mathbb F_4^\times\). Thus \(a+b=c\). For any \(\gamma\in C\), let \(x=a\gamma\) and \(y=b\gamma\). The chord involutions of the distinguished norm circle through \(x\) and through \(y\) commute. More explicitly, in units of \(c\gamma\) a point has coordinate \(p\in C\), and the chord through \(a/c\) sends \(p\) to
\[
 \frac{p+a/c}{1+(a/c)p}.
\]
This follows by imposing that the difference vectors from \(a/c\) to the two points are \(K\)-proportional and using \(\bar p=p^{-1}\). The involution fixes \(p=1\). On the coordinate \(z=1/(p+1)\) it acts by adding \(\alpha=a/(a+c)=a/b\). The chord through \(b/c\) acts by adding \(\beta=b/a\). These are the two generators of \(\mathbb F_4\) over \(\mathbb F_2\). The points of \(C\setminus\{1\}\) correspond exactly to \(z+\bar z=1\): this identity follows from \(\bar p=p^{-1}\), and conversely it implies \(N(1+1/z)=1\).

For each \(z\) of trace one over \(K\), let \(p_0,p_1,p_2,p_3\) denote the four physical cap labels
\[
 c\gamma\left(1+\frac{1}{z+\lambda}\right),
 \qquad \lambda=0,\alpha,\alpha+\beta,\beta,
\]
in this order. They are distinct and all have norm \(c^2\). The chords \(p_0p_1,p_2p_3\) pass through \(x\), and the chords \(p_1p_2,p_3p_0\) pass through \(y\). Define
\[
 x'=x+p_0+p_1,\quad x''=x+p_2+p_3,\qquad
 y'=y+p_1+p_2,\quad y''=y+p_3+p_0.
\]
Whenever \(d\) is the difference of two points of the same norm, the affine \(K\)-line through them is the line \(B_N(d,w)=N(d)\). On it translation by \(d\) preserves the norm, by the polar identity in characteristic two. Thus the four chord blocks are
\[
 \{p_0,p_1,x,x'\},\quad \{p_2,p_3,x,x''\},\quad
 \{p_1,p_2,y,y'\},\quad \{p_3,p_0,y,y''\}.
\]
The sum of the four distinguished points is
\[
 D=p_0+p_1+p_2+p_3=\frac{c\gamma}{z^4+z}\ne0.
\]
Here \(\sum_{\lambda\in\mathbb F_4}1/(z+\lambda)=1/(z^4+z)\) by logarithmic differentiation. The denominator is in \(K\) since conjugation sends \(z\) to \(z+1\), and it is nonzero since \(z\notin K\). We have \(x'+x''=y'+y''=D\). Both pairs therefore lie on the same line \(B_N(D,w)=N(D)\), giving a fifth block \(\{x',x'',y',y''\}\). These are five distinct noncentral blocks. Each of the ten labels occurs twice, so at least one of the five blocks has even \(f\)-sum.

There are \(Q(Q+1)\) parameter pairs \((\gamma,z)\) for each of the three choices of distinguished level. For a fixed choice, a block among the four chords has at most eight parameter incidences. Choose which of its two nondistinguished points is \(x\) or \(y\), determining \(\gamma\). A fixed distinguished point of the block then belongs to one of the four shifts of \(z\), determining \(z\) up to four choices. A block used as the fifth block has at most four parameter incidences. Its same-level difference \(D\) determines \(\gamma\) uniquely since \(D\in\gamma K\) and \(C\cap K^\times=\{1\}\), and \(z^4+z=c\gamma/D\) has at most four roots. Over all choices a noncentral block is a chord for two choices and the fifth for one, so it has at most 20 incidences in total. Thus at least \(3Q(Q+1)/20\) blocks have even sum, which is a fifth of the \(3Q(Q+1)/4\) noncentral blocks. There are \(Q+1\) \(K\)-directions, so some direction has at least \(3Q/20\) even blocks, much larger than the earlier \(O(Q^{3/4})\) necessary bound for \(J\)-avoidance.

There is also a deletion margin. If at most \((3/10-\epsilon)(Q+1)\) nonzero base labels are removed before the one-bit restriction, a fixed \(\epsilon>0\) still leaves \(\Omega_\epsilon(Q^2)\) parameter configurations with all ten labels present. Across all choices of distinguished level, each nonzero label occurs in exactly \(10Q\) parameter configurations. Rotation by \(C\) gives uniformity on its circle, and the level occurs in four positions when distinguished and in three positions for each of the other two choices. Subtract the parameter configurations meeting a deleted label and use the same bounded incidence count. There are still \(\Omega_\epsilon(Q)\) surviving even blocks in some direction. The previous compatibility count works with just those blocks, proving the same forbidden-pattern conclusion. This deletion margin does not cover all sparser base restrictions or arbitrary height subsets.

The [finite verification](scripts/check_cap_five_block_parity.py) checks every parameter for one distinguished level at \(q=8\), yielding 1,040 distinct five-block dependencies. Each has ten distinct labels of multiplicity two.

## Disjoint triangle augmentation from distance-two pairs

Let \(G\) be any \(J=K_{4,4}-e\)-free graph. Call a pair \(x,y\) usable if it is nonadjacent and has no simple three-edge path between its endpoints. Take vertex-disjoint triples such that all three pairs of each triple are usable. Adding the triangles on these triples preserves \(J\)-avoidance.

Indeed an added triangle collection cannot contribute three edges to a four-cycle, because three edges of a four-cycle form a four-vertex path. It also cannot contribute exactly one edge to a four-cycle, because the other three edges would form an old three-edge path joining a usable pair. Thus every four-cycle of a putative \(J\) has an even number of added edges. This means that the added edges on \(J\) are exactly the crossing edges of a cut of \(J\). To see this, choose a full row and a full column of \(J\). For any edge away from these roots, its four-cycle with the roots fixes its binary edge label as the sum modulo two of the other three. This represents each label as the sum of two vertex labels.

There is no nonempty cut of \(J\) with maximum degree at most two and without a four-cycle. If either of the two cross blocks of the cut has a side of size four, a vertex across from that side has at least three neighbors. Otherwise, for a nonempty cut both blocks have two positive sizes, and the sums of their respective row and column sizes are four. A block of sizes \(2,3\) or larger in both dimensions contains a four-cycle, even after losing one edge. A block of sizes \(1,3\) needs the missing edge to satisfy the degree bound, as does a block of sizes \(2,2\) to avoid a four-cycle. The only feasible complementary sizes are two blocks of sizes \(2,2\), or one of sizes \(1,3\) with one of sizes \(3,1\). Both cases demand a missing edge in both blocks. The single missing entry of \(J\) cannot supply these. This proves the augmentation.

If \(G\) has no triangles or five-cycles, every pair with a common neighbor is usable. An edge on such a pair would form a triangle, and a three-edge path together with the two-edge path is an odd closed walk of length five. Greedily choose triples of unchosen old neighbors at any vertex. When this stops, every vertex has at most two unchosen neighbors. If the minimum degree is \(\delta>0\), at most \(2n/\delta\) vertices are unchosen. Thus the augmentation gains at least \(n-2n/\delta\) edges.

More generally, write \(B\) for the number of rooted wedges \(xz,zy\) with a nonusable endpoint pair. If the graph has maximum degree \(\Delta\) and \(C_i\) denotes its \(i\)-cycle count, then
\[
 B\le 5C_5+(6\Delta+3)C_3.
\]
An adjacent endpoint pair gives a triangle. For a nonadjacent pair with a three-edge path, either the wedge center is outside its interior, giving a five-cycle, or it lies inside, giving a triangle and an incident edge. There are at most five wedges per five-cycle and at most \(6\Delta\) of the second kind per triangle. Greedily choose usable triples among old neighborhoods. If \(R\) is the unchosen set and \(s_z=|N(z)\cap R|\), the usable-pair graph on those \(s_z\) neighbors has no triangle, so Mantel's theorem gives \(B\ge\sum_z(s_z^2/4-s_z/2)\). In particular \(B\ge(\sum_z s_z)^2/(4n)-\sum_z s_z/2\). At minimum degree \(\delta\) this leaves \(O((n+\sqrt{nB})/\delta)\) unchosen vertices. At order \(n\) with at least \((1/2-o(1))n^{5/3}\) edges, an \(F\)-free or \(F'\)-free extremizer attaining \(\operatorname{ex}(n,J)\) would therefore require \(5C_5+(6\Delta+3)C_3\ge(1/4-o(1))n^{7/3}\), since no first triple can be chosen. This is conditional progress toward the unrestricted comparison.

## The retained-cone comparison tolerates arbitrary old-edge edits

For sufficiently small absolute \(c>0\), at order \(q^3\) the strict retained-cone comparison still holds when at most \(cq^2\) old labels are removed, up to \(cq^{7/3}\) remaining old edges are deleted, and arbitrary edges are added on the old labels as well as into and among the new vertices. The comparison is again to the antipodally decorated tangent graph for the indicated odd fields.

First suppose no old edges were added, and the maximum old-edge loss at any retained vertex, excluding incidences to the removed labels, is at most \(k=\kappa q^{1/3}\) for small absolute \(\kappa\). Use \(X,B_X,S\) as in the retained-cone proof. We modify the slice assertion to use the **surviving** old neighborhood of a retained root \(a\), writing \(S_a\) for the slice and \(t=|S_a|\). Suppose \(t\ge q/2\) and at least \(t/5\) elements of the slice are outside \(B_X\). At an edge \(ab\), \(b\in S_a\setminus B_X\), the old incidence chart has at most \(\eta q\) points from removed old labels and at most \(k\) additional points whose edge to \(b\) was deleted. To protect all column-line incidences as well, count an affine point as erased if some old edge from that point to a member of \(S_a\) was deleted. Put \(w(x)=|N_R(x)\cap S_a|\), where \(R\) is the set of deleted edges between surviving old labels. The total of these extra erasure counts over \(b\in S_a\) is at most
\[
 \sum_x w(x)|N_A(x)\cap S_a|=O(k t^{5/3}+ k t).
\]
For this estimate \(w\le k\), \(\sum w\le kt\), and \(\sum_x\binom{|N_A(x)\cap S_a|}{3}\le2\binom t3\) by old \(K_{3,3}\)-avoidance. Apply Hölder to the cube moment, with weight \(w\), after excluding the term from degrees at most two. Consequently, for sufficiently small \(\kappa\), all but fewer than \(t/10\) choices of \(b\) have extra erasure count below any prescribed small multiple of \(t\). For the passing \(b\)'s outside \(B_X\), the total erased points is a small multiple of \(t\). Apply the deleted-point pencil lemma, discarding the full old unit circle as before, with its line-count threshold less than \(t/4\). At most one \(b\) fails the size test, and the common-component and outsider arguments give exactly the same planar slice. In the outsider argument the erased points now also include all broken column incidences, so the two chosen intersections certify surviving edges.

All but \(O_\epsilon(q^2)\) old roots are regular for this modified assertion for a high neighborhood with \(|S\cap B_X|\le q^2/10\). Use the original degree and variance bounds, discard roots with original slice larger than \(2q\), and note that at most \(k=o(q)\) neighbors are lost at a root. The exact affine-hyperplane containment proof goes through with two adjustments. When testing a small set \(T\) of \(O(q)\) points inside a hyperplane, add all roots incident to deleted edges into \(T\) to its exceptional set. There are at most \(k|T|=O(q^{4/3})\) such roots, and the same third-moment estimate applies to the full-incidence counts. In the outsider proof use, for its one slice test, the neighborhood \(S'=(S\cap H)\cup\{z\}\) instead of \(S\), which is permitted since deleting cross edges preserves avoidance. The original common-neighbor count gives many \(a\in N_A(z)\) with slightly more than \(q/2\) neighbors in \((S\cap H)\setminus B_X\). The pointwise loss \(k\) is \(o(q)\), and at most \(k+r\) of these roots are unavailable at \(z\), so a retained root adjacent to \(z\) can be chosen. Its trimmed slice size is at most \(2q+1\), and at least a fifth of its points are outside \(B_X\). This gives the same contradiction from its plane. If the containing affine hyperplane is \(N_0(v)\) for a retained isotropic \(v\), its own slice has size \(|S|-k\) or larger, and the modified assertion again contradicts planarity.

The internal-edge certificates also survive the old-edge cap. In the domino proof for \(B(v,w)\ne1\), the complete link on the two ideal neighborhoods has \(\Omega(q^4)\) four-cycles, since almost every central edge gives \(\Omega(q)\) cycles. Each link edge is in \(O(q)\) cycles, using the bound of two on the common neighbors of distinct same-side old labels in that link. Its maximum degree is at most \(2q\), after the same exclusion of isotropic representatives as old labels. Deleting the \(\epsilon q^2\) neighborhood omissions on each side and the at most \(O(kq^2)\) old link edges still leaves \(\Omega(q^4)\) cycles. Some edge then has \(\Omega(q)\) cycles and yields a domino on distinct old labels. In the nonisotropic \(B(v,w)=1\) certificate, preserve dual conics with at least \(q/2\) surviving candidates, using the same conic-incidence bound. Projective orthogonality gives \(\Omega(q^3)\) perpendicular pairs of the surviving secants. Each deleted old edge of their central complete block excludes at most two such pairs, since each old endpoint determines its line through the representative. There are at most \(O(kq^2)=o(q^3)\) deleted edges to count. The two added old candidates in the dual conics can avoid the at most \(2k\) missing incidences to the opposite secant endpoints. The shared-isotropic-representative argument only needs the link to retain \(\Omega(q^3)\) edges, which is unaffected by \(O(kq^2)\) deletions.

The counting step is therefore unchanged apart from subtracting any remaining old-edge losses. The exceptional high neighborhoods still have uniform excess \(o(q^2)\), since the total old loss apart from the removed vertices is \(O(q^{10/3})=o(q^4)\) and the robust one-vertex estimate applies. Choose constants to leave an absolute positive multiple of \(q^3\) as margin over the retained-cone upper count.

For the stated arbitrary edits, move out of the retained core every label losing more than \(\kappa q^{1/3}\) old edges. Their number is at most \(2cq^{7/3}/(\kappa q^{1/3})=O(cq^2/\kappa)\). In addition apply the [stronger retained-core edit bound](#a-stronger-edit-cost-on-a-retained-cone-core) to the old-only graph, representing the initially removed labels as isolated old copies for that bound. The total old edge loss in this representation is \(O(cq^4+cq^{7/3})\), so another \(O(cq^2)\) exceptional old labels account for all but \(O(cq^2)\) old nonpairing additions. Include these exceptional labels among the moved labels, and erase those remaining \(O(cq^2)\) nonpairing edges within the core. Treat all moved retained vertices as new vertices, preserving their arbitrary edges outside the core. The number of deleted old labels is still a sufficiently small multiple of \(q^2\) if the original \(c\) was small, and surviving pointwise losses meet the cap. The erased additions cost \(o(q^3)\), which is absorbed by the strict margin. This proves the assertion.

## Full heights on a single norm circle

Let \(q=2^m\) with \(m\) odd and keep every height on the single norm-one circle \(N_{E/K}(x)=1\), with the trace-polar pairing in the three-norm construction. For all sufficiently large \(q\) this graph contains \(K_{4,4}\), even with an arbitrary constant added to the pairing rule. Therefore a correction of the full three-norm lift by a table of shifts depending only on the two norm levels cannot avoid \(J\).

Use \(K=\mathbb F_q(\omega)\), \(\omega^2+\omega+1=0\). Its element \(\omega\) has absolute trace one and relative trace to \(\mathbb F_q\) equal to one. Choose \(E=K(\theta)\) with \(\theta^2+\theta+\omega=0\), so \(N(a+b\theta)=a^2+ab+\omega b^2\). The \(\mathbb F_q\)-plane \(L=\mathbb F_q+\mathbb F_q\theta\) is self-perpendicular for the trace-polar pairing, since the norm polar on it takes values in \(\mathbb F_q\). We count exactly \((q-2)(q-8)/24\) four-point sections among the affine translates
\[
 (A\omega+B\omega\theta)+L,\qquad A,B\in\mathbb F_q,\quad B\ne0.
\]
Writing their coordinates as \(a=x+A\omega,\ b=y+B\omega\), the equations for norm one are
\[
 x^2+xy+A^2+AB+B^2=1,\qquad
 y^2+Bx+Ay+A^2+AB=0.
\]
Set \(A=tB,\ y=Bz\). The second equation determines \(x=B(z^2+tz+t^2+t)\), and the first becomes
\[
 z^4+z^3+(t^2+t)(z^2+z)+t^4+t+1=B^{-2}.
\]
The expression on the left is never zero for \(z\in\mathbb F_q\), because for \(B=1\) it is the norm of the nonzero point with these coordinates and \(y+\omega\ne0\).

To count the split quartics with four distinct roots, start with a normalized set \(\{0,a,b,1+a+b\}\), where \(a\notin\{0,1\}\) and \(b\notin\{0,1,a,a+1\}\). If \(e_i\) denotes its elementary symmetric sums, then
\[
 e_2+e_3=(1+a)b^2+(1+a^2)b+a^2+a.
\]
The absolute trace of this expression is a nonzero linear functional of \(b\): its coefficient after moving the square by trace invariance is \(\sqrt{1+a}+1+a^2\), which is nonzero since \(a^4=a\) would force \(a\in\mathbb F_2\). All four forbidden \(b\) have trace zero. There are thus exactly \(q/2-4\) valid choices of \(b\) for each \(a\). Choose the unique \(u\) with \(u^2+u=e_2+e_3\) and \(\operatorname{Tr}(u)=\operatorname{Tr}(e_2)\); uniqueness uses odd \(m\), since the two roots differ by 1. Translating the four roots by \(u\) makes their second and third symmetric sums equal with trace zero, retaining first symmetric sum 1. Conversely each resulting unordered root set comes from exactly 24 ordered normalized choices: choose which root was \(u\), and then the order of the three remaining roots. For each such set there are two choices of \(t\) at trace zero, and the constant coefficient determines a unique \(B\ne0\) for each. The nonvanishing observation rules out the invalid zero target. This proves the displayed count.

For \(q\ge32\) at least two such four-point sections are available. Distinct translates are disjoint, and self-perpendicularity makes the edge equation on them separate into a row term and a column term. Choosing one height of an anchor therefore supplies all eight heights of a \(K_{4,4}\), for any constant shift. The [finite section check](scripts/check_single_norm_sections.py) confirms the formula at \(q=8,32,128\).

### Additive quotients of an odd-field Brown distance graph along an isotropic line

Write the quadratic form in split coordinates \(Q(x,y,z)=xy+\delta z^2\), and let the edges have \(Q(u-v)=r\ne0\). In a quotient by a nontrivial additive subgroup of the \(x\)-axis, scale the hyperbolic coordinates so the subgroup contains \(\mathbb F_p\) on that axis, where \(p\) is the odd characteristic. A row with \(y=0\), \(x\) in the zero coset and \(z\in\mathbb F_p\) is adjacent to every column with \(y=v\), \(x\) in the coset \(r/v\) and \(z\in\mathbb F_p\), whenever \(\delta/v\in\mathbb F_p^\times\). This is the shift equation \(xv+\delta(z-z')^2=r\) modulo the axis subgroup, up to changing sign of representatives. For \(p\ge5\) it gives \(K_{4,4}\). For \(p=3\), choose the three rows at \(y=0\), three columns at \(y=v\), and one further column at \(y=-v\) with \(x\) in the coset \(-r/v\). The fourth row can be taken at \(y=-v\) with \(x\) in the coset \(r/v-r/(2v)\) and \(z\in\mathbb F_3\) distinct from the further column's \(z\). Its edges to the three columns at \(y=v\) satisfy the shift equation because \(2v\) is also an allowed nonzero level. This gives \(J\), irrespective of whether the fourth cross entry is present. Quotient vertices in all these positions are distinct by their \(y,z\) coordinates. Thus these additive Brown quotients cannot supply a larger fifteen-edge-free coefficient.


## Matching augmentation outside the neighborhood of a biclique transversal

Let \(G\) be \(J=K_{4,4}-e\)-free with \(n\) vertices and \(m\) edges. Let \(Z\) meet every old \(K_{3,3}\), and put \(U=V(G)\setminus N[Z]\), \(u=|U|\). If \(u\ge \epsilon n\) and \(m=O(n^{5/3})\), then at least \(\Omega_\epsilon(n^{2/3})\) edges of a matching can be added while preserving \(J\)-avoidance. This applies to either fourteen-edge avoidance class when its extremizer has the indicated transversal. In particular it would suffice to find such an extremizer with \(\Delta\le Cn^{2/3}\) and a transversal of size at most \(n^{1/3}/(2C)\).

First, each nonedge \(xy\) of \(U\) is safe individually. In a proposed copy using it, put \(x\) on the row side and \(y\) on the column side, reversing the parts if the sole missing edge meets \(y\). Delete row \(x\). If the missing edge is incident with another row, delete its column. If the missing edge meets \(x\), delete the column at its other endpoint. The result is an old \(K_{3,3}\), with its three rows in \(N_G(y)\), its column \(y\) in \(U\), and its other two columns in \(N_G(x)\). It avoids \(Z\), a contradiction.

Call two pair blocks incompatible if there are two vertex-disjoint old edges between them. Take a matching of nonedges on \(U\) whose pair blocks are pairwise compatible. In a proposed \(J\) using two or more new matching edges, no vertex of \(Z\) can occur, because it would miss the opposite endpoint of each of those edges. If the copy uses exactly two new matching edges, their two alternate cross entries cannot both be old by compatibility. One is therefore the missing entry. Delete its row and column to get an old \(K_{3,3}\) disjoint from \(Z\); the deletions cover both new edges. If the copy uses three or more new matching edges, every pair of them has a missing alternate entry, and these entries are distinct. This is also impossible.

Choose a uniform pairing of \(U\), leaving out one fixed vertex if necessary. The expected number of old edges chosen as pairs is \(O(m/u)\). Every incompatible block pair is witnessed by a disjoint pair of old edges. For any such edge pair, the probability that its four endpoints form two blocks in one of the incompatible pairings is \(O(u^{-2})\). Thus the expected number of incompatibilities is \(O(m^2/u^2)\). With positive probability both counts are bounded by four times their respective expectations. Discard the old paired edges. The incompatibility graph still has \(\Omega_\epsilon(n)\) vertices and \(O_\epsilon(n^{4/3})\) edges. The random-order independent-set bound \(v^2/(v+2e)\) supplies the claimed augmentation. Moreover, in any \(J\)-saturated host, \(U\) must already be a clique by individual safety and hence has at most seven vertices.

## A regular saturation example in a line graph

Let \(H\) be a finite simple graph of maximum degree at most seven. Its line graph avoids \(F=K_{4,4}-M_2\). To see this, take the two full rows in a proposed \(F\), viewed as edges of \(H\). If disjoint, their only possible four columns are the four cross edges between the two endpoint pairs. No other edge sees three of those columns. If the full rows meet at \(a\), each column is in the star at \(a\) except possibly the edge joining their other endpoints. With four star columns, any row seeing three is another star edge, which requires eight distinct edges at \(a\). With three star columns and the exceptional column, any nonstar row seeing at least three would have to meet two star columns and the exceptional edge. The noncentral endpoints of the star columns differ from both endpoints of the exception, so this is impossible. The two deficient rows must then both miss the exceptional column, which does not realize the two disjoint omissions of \(F\).

Every \(K_{3,4}\) in \(L(H)\) lies in a seven-edge star, by the same argument on two full rows. In particular, \(L(H)\) is \(J\)-saturated exactly when for every two disjoint base edges \(e,f\), some endpoint of one has degree seven and is adjacent in \(H\) to both endpoints of the other. Indeed, adding the line-graph nonedge represented by \(e,f\) requires a \(J\) in which the missing edge meets the new edge, by \(F\)-avoidance. The \(K_{3,4}\) in the copy is a star with one of \(e,f\) among the four columns. The remaining base edge must see two other star columns. This gives the stated endpoint condition. Conversely use the seven-edge star with the two columns at the endpoints of the remaining base edge, along with its newly added neighbor and any fourth star column. The graph \(L(K_8)\) is therefore a 12-regular, 28-vertex saturated example in the matching-deletion class.

The construction by line graphs of maximum degree seven cannot give saturated examples of arbitrarily large order. Fix one base edge \(ab\). By the condition just proved, every base edge meets \(\{a,b\}\cup N_H(a)\cup N_H(b)\), a set of size at most fourteen. There are at most 98 base edges.

### Quantitative thinning of a single norm level

In the preceding single norm-circle calculation, set \(M=(q-2)(q-8)/24\) and \(S=q^2+1\), with \(q\ge32\). Multiply the self-perpendicular plane by each of the \(S\) norm-one elements, counting rotations with multiplicity. Each rotated plane has \(M\) full four-point sections. Each circle point is in exactly \(4M\) full sections summed over the rotations, by the regular action on the circle. For one rotation and any two full sections, the \(q\) copies of \(K_{4,4}\) using the two sections are vertex-disjoint: each of the eight heights is a translate of the parameter height. Hence if \(D_i\) height vertices are deleted in section \(i\), then \(D_i+D_j\ge q\) for every pair \(i,j\), so \(\sum_iD_i\ge qM/2\). Summing over rotations requires at least \(qS/8\) height deletions for \(J\)-avoidance. With height vertices retained but arbitrary edges deleted, two edges must be removed from each of the \(q\binom M2\) edge-disjoint copies per rotation. Any edge can appear in at most one copy per rotation and can appear in at most \(4M\) rotations by looking at either endpoint. This requires at least \(qS(M-1)/4\) edge deletions.


### Linear augmentation by a single star

The transversal criterion also allows every missing edge from one \(x\in U\) to \(U\setminus\{x\}\) to be added simultaneously. If a new copy uses one added edge, the individual safety proof applies. If it uses two or more, orient \(x\) as a row and remove it. Remove the column incident to the sole missing edge, or a column of choice if the missing edge meets \(x\) and its column can already be ignored. At least one new leaf remains among the three columns. Every remaining column is either an old neighbor of \(x\) or a new leaf, and hence lies outside \(Z\). Each remaining row is an old neighbor of the surviving leaf, so lies outside \(Z\) as well. The remaining old \(K_{3,3}\) contradicts the transversal. As a result the same linear-size hypothesis on \(U\) guarantees \(\Omega_\epsilon(n)\) added edges, with the earlier \(\Omega_\epsilon(n^{2/3})\) bound still available when the added graph is required to be a matching.

## Multiplicative height quotients and arbitrary deletion on one side

Let \(k=\mathbb F_q\), \(K=\mathbb F_{q^2}\), and \(H\le k^*\) have size \(h\ge2\). On \(K\times k^*/H\), join labels when \([\mathrm N(x+y)]=ab\), where \([\,\cdot\,]\) denotes the multiplicative coset, with undefined coset for zero. The same conclusion holds for the norm of \(x-y\). Keep the whole row side, and any set \(D\) of column labels, allowing row and column labels to refer to the same graph. There is an absolute \(C\) such that \(|D|>Cq^{5/2}/h\) forces a \(K_{4,4}\) with eight distinct labels and with columns in \(D\). In particular the complete quotient fails for all sufficiently large \(q\), uniformly over \(H\).

**Odd characteristic.** Write \(K=k+k\omega\) with \(\omega^2=\delta\) nonsquare, and take a nonidentity \(\lambda\in H\). Group same-height column pairs by midpoint \(m\in K\) and direction \(dk\), where \(d\in K^*\) is a fixed representative per direction. In each cell, record \((T,a^{-1})\) if \(T\) is a nonzero square, \(a\) is a height coset and both column labels \((m\pm d\sqrt T,a)\) are kept. For records \((T,a^{-1}),(S,b^{-1})\), put \(t=S/T\). A lift \(r\) of \(a/b\) with \(r\ne1\) gives two common rows if
\[
 U_r=\frac{T-rS}{\delta(1-r)}
\]
is a nonzero square. For the sum model their centers are \(-m\pm d\omega\sqrt{U_r}\), and their common row height is \([\mathrm N(d)(T-\delta U_r)]/a\). The norm ratio at the two pairs of columns is \(r\). The difference model uses \(m\) instead of \(-m\). If both \(r\) and \(\lambda r\) satisfy the square condition, then \(T\ne S\) and their two values of \(U\) differ by injectivity of the fractional-linear expression in \(r\). This gives four distinct rows and four distinct columns.

For a bound on the number of compatible records, use the weights on the group of differences \(k^{*2}\times k^*/H\) given by counting all lifts \(r\) with both square conditions. They define a convolution matrix on that group, using the coordinate \(a^{-1}\) above. Its constant Fourier eigenvalue is \((q-1)^2/8+O(q)\) and each nonconstant eigenvalue is \(O(q)\), uniformly in \(H,\lambda\). Indeed, substitute \(x=r,y=rt\), so the condition that \(t\) is a square has indicator \((1+\chi(x)\chi(y))/2\). Apart from \(O(q)\) exceptional pairs with \(x\) or \(y\) in \(\{1,\lambda^{-1}\}\), the other two conditions have product indicator
\[
 \tfrac14(1-\chi(1-x)\chi(1-y))
             (1-\chi(1-\lambda x)\chi(1-\lambda y)).
\]
Here \(\chi\) is the quadratic character and the minus sign for each square test comes from dividing by the nonsquare \(\delta\). Extend a character \(\alpha\) of \(k^{*2}\) to \(k^*\) and let \(\beta\) be a character of \(k^*/H\), lifted to \(k^*\). The character of the difference in these variables is \((\beta/\alpha)(x)\alpha(y)\). Each summand with at least one factor of the form \(\chi(1-x)\) or \(\chi(1-\lambda x)\) factors into two one-variable multiplicative character sums of size \(O(\sqrt q)\). The shifted linear factors have distinct roots, different from zero, so the Weil bound applies also in the presence of the character at \(x\) or \(y\). The remaining constant-in-the-shifted-factors term vanishes unless the group character is trivial, when it contributes \((q-1)^2/8\). The exceptions contribute \(O(q)\).

The group has size \((q-1)^2/(2h)\). Hence, among a set of \(s\) records, the total directed weight is at least \(c h s^2-C_1 q s\), by the Fourier expansion of its indicator and Parseval. For the sum model the prospective row line and column line are transverse and meet in at most one center, so at most one value of \(U\) can cause a row to coincide with a column. For each first record and second squared parameter \(S\ne T\), the lifts with either \(U_r\) or \(U_{\lambda r}\) equal to that forbidden value number at most two, and each determines the second height coset. Thus deleting all bad incidences removes weight \(O(qs)\). In the difference model the row and column lines meet only at \(m\) and no chosen center is \(m\). A cell with more than \(C_2q/h\) records therefore supplies the desired copy.

**Characteristic two.** Group same-height column pairs by their nonzero difference \(d\in K^*\) and affine line \(m+dk\), fixing a representative \(m\) of each line. The two columns have coordinates \(m+dy,m+d(y+1)\), with common height \(a\). Record \((T,a^{-1})\) for \(T=y^2+y\) in the absolute trace-zero group \(A\) of \(k\). The row centers are \(m+dz,m+d(z+1)\), where \(z^2+z+\nu=0\) and \(\operatorname{Tr}_{k/\mathbb F_2}\nu=1\). These centers are outside the column line. Their norm incidences to the pair of columns are \(\mathrm N(d)(T+\nu)\). For two column records of parameters \(T,S\), the required ratio \(r\in a/b\) gives
\[
 \nu_r=\frac{T+rS}{1+r}= S+\frac{T+S}{1+r}.
\]
Require absolute trace one for both \(\nu_r\) and \(\nu_{\lambda r}\), where \(\lambda\in H\setminus\{1\}\). This again requires \(T\ne S\) and gives distinct row pairs.

The lift-count kernel on \(A\times k^*/H\) has constant eigenvalue \(q(q-1)/8+O(q)\) and all other eigenvalues \(O(q)\). To see this, expand the product of the two trace indicators. Apart from the constant term, their additive frequencies on \(A\) are
\[
 (1+r)^{-1},\quad (1+\lambda r)^{-1},\quad (1+r)^{-1}+(1+\lambda r)^{-1}.
\]
The forbidden \(r=1,\lambda^{-1}\) contribute \(O(q)\) to the difference from expanding the constant term over all \(r\). Each displayed function is nonconstant of degree at most two. A prescribed additive frequency on \(A\) specifies its value modulo \(\mathbb F_2\), so it matches only \(O(1)\) values of \(r\). Additive orthogonality in \(T+S\in A\) bounds every nonconstant-term contribution by \(O(q)\). The constant term gives the displayed main eigenvalue only for the trivial group character. Thus a cell with more than \(C_2q/h\) records suffices here as well.

In both characteristics, each unordered pair of retained columns at the same height gives one record, and there are at most \(2q^3\) cells. If \(D_a\) is the set at height \(a\), then these records number
\[
 \sum_a\binom{|D_a|}{2}\ge \tfrac12\left(\frac{h|D|^2}{q-1}-|D|\right).
\]
For \(|D|>Cq^{5/2}/h\) this forces a cell exceeding the indicated threshold. The kernel argument applies specifically to full rows, and leaves simultaneous arbitrary thinning on the two sides open.


## The fifteen-to-sixteen step on nine vertices

The quotient argument below proves \(f(n;9,16)/n^{3/2}\to\infty\). The upper bound previously used to infer strictness at \(15\to16\) is withdrawn. The \(k=9\) comparison and the four analogous comparisons for \(k=10,11,12,13\) are open in this research record.

**Correction to the heavy-pair proof.** In the link from \(U=N(v)\) to the other vertices on \(v\)'s side, a heavy triangle of pairs in \(U\) chooses its three triangle vertices in \(U\). Its distinct common-neighbor witnesses lie on \(v\)'s side. The root contributes its three edges to the triangle vertices. The intended upper-bound pattern instead has the root on the triangle side and adjacent to all chosen witnesses. The link argument therefore does not embed that pattern. For \(k\ge10\) the claimed \(O_k(n^{3/2})\) upper bound at \(\ell=3k-12\) also contradicts the random-alteration lower bound
\[
 f(n;k,\ell)=\Omega_{k,\ell}\bigl(n^{2-(k-2)/(\ell-1)}\bigr).
\]
Indeed take a binomial random graph with edge probability a sufficiently small constant times \(n^{-(k-2)/(\ell-1)}\), and delete one edge per copy of the fixed forbidden graph. The expected number of edges exceeds the expected copy count by a positive multiple of the displayed power. The exponent at \(\ell=3k-12\) exceeds \(3/2\) for \(k\ge10\).

The sixteen-edge pattern not containing \(K_{3,3}\) in the bipartite case is \(J_9=K_{4,5}-M_4\), the cone over the cube. The remaining bipartite candidates have a \(K_{3,3}\) lower bound and the nonbipartite candidates a quadratic lower bound.

### Four points and regular polygons of prime order

Let \(\ell\) be any odd prime and \(\mu_\ell\) the complex group of \(\ell\)-th roots of unity. If all four triples of a four-point set lie in direct affine images of \(\mu_\ell\), then the four images coincide. Here direct affine means a map \(z\mapsto u z+v\) with \(u\ne0\). Normalize the four points to \(0,1,r,s\). All triples are noncollinear. Each difference of two points has quotient by its complex conjugate in \(\mu_\ell\), since the quotient of any two such line-direction factors in the same regular polygon is in \(\mu_\ell\), and the triangles share edges with the initial triangle or with a triangle containing \(0,1\). In detail, the first two triangles \(0,1,r\) and \(0,1,s\) determine this assertion for their five edges using the normalized edge \(0,1\). The third triangle \(0,r,s\) supplies it for \(r,s\). Write the five factors in order as \(a=r/\overline r\), \(b=(r-1)/(\overline r-1)\), \(c=s/\overline s\), \(d=(s-1)/(\overline s-1)\), and \(e=(s-r)/(\overline s-\overline r)\).

Fix a primitive root \(\zeta\) and denote their exponents by \(A,B,C,D,E\) in \(\mathbb Z/\ell\). The exponents \(A,B,C,D\) are nonzero. Noncollinearity in the four triples means that each of \(\{0,A,C\}\), \(\{0,B,D\}\), \(\{A,B,E\}\), and \(\{C,D,E\}\) consists of three distinct exponents. Solving for the two conjugates and substituting their difference gives
\[
 (c-e)(d-1)(b-a)=(a-e)(b-1)(d-c).
\]
After expansion, the positive exponents and negative exponents must agree as multisets. Indeed the difference of their counting polynomials has degree at most \(\ell-1\), vanishes at \(\zeta\), and has value zero at \(1\), so divisibility by \(1+X+\cdots+X^{\ell-1}\) forces it to be zero. The two lists are
\[
 \begin{array}{c|rrrrrr}
 +&B+C+D&A+B+C&A+D&E+A+D&E+B&E+C\\
 -&A+C+D&B+C&E+A&A+B+D&E+B+C&E+D.
 \end{array}
\]
The first two positive entries can only match the third and sixth negative entries, by the distinctness conditions. One pairing gives \(E=B+C\) immediately. The other gives \(B+C+D=E+A\) and \(A+B+C=E+D\), hence \(2(D-A)=0\) and again \(E=B+C\). In the remaining matching, \(E+B\) and \(E+C\) must occupy \(A+C+D\) and \(A+B+D\), since their matches to \(B+C\) or \(E+B+C\) would force a zero exponent among \(B,C\). One pairing gives \(A+D=B+C\) immediately. The other gives \(2B=A+D=2C\), again implying \(A+D=B+C\). This says that the cross ratio \(r(s-1)/(s(r-1))\) equals its conjugate. The four points therefore lie on one circle. Each affine image of \(\mu_\ell\) through a triple has this circumcircle, and on a fixed circle one vertex specifies the full regular \(\ell\)-gon.

**Transfer to finite fields.** For fixed \(\ell\), exclude finitely many rational characteristics. Then the same conclusion holds for affine copies of the order-\(\ell\) multiplicative subgroup in a finite field containing it. To justify the transfer, normalize two of the four points to \(0,1\). In each triangle, the ratio defined by an ordered pair and the third point is a value of the form \((\zeta^j-1)/(\zeta^i-1)\), with indices nonzero, distinct, and taken modulo \(\ell\). In particular the normalized third and fourth points \(r,s\) lift to a fixed finite list in \(\mathbb Q(\zeta)\). For every possible \(r,s\) and ordered choice of images of three roots for each of the four triangles, write all required equalities as equalities of elements of \(\mathbb Q(\zeta)\) after clearing the indicated nonzero denominators. Exclude the primes dividing the norms of those denominators or of any nonzero difference in these finitely many tests, and exclude \(\ell\). Reduction via a specified primitive \(\ell\)-th root in the finite field then preserves the truth of all tests. Any finite-field configuration lifts to the complex ones just proved, and equality of the four affine copies reduces back to equality of their finite-field copies.

### A lower bound with arbitrarily large constants

Use the Füredi quotient of \(k^2\setminus\{0\}\), where \(k=\mathbb F_q\) and \(q\equiv1\bmod\ell\). Its vertices are scalar orbits under the order-\(\ell\) group \(L\le k^*\), with distinct orbits adjacent when their representative dot product lies in \(L\). Each vertex has degree \(q\) up to deletion of its possible loop, because the affine line of vectors having dot product one with a fixed representative parametrizes the neighbor orbits without repetition. Thus with \(N=(q^2-1)/\ell\) vertices the edge count is \((\sqrt\ell/2+o(1))N^{3/2}\).

In a proposed \(J_9\), root at the column \(v\) adjacent to all four rows. Choose the representatives of its neighbors on the affine line with dot product one, and parametrize this line by \(t\in k\). A different witness with at least one neighbor on the line acts by a nonconstant affine linear function \(t\mapsto a+bt\): a constant affine function with value in \(L\) would be another representative of \(v\), and every other constant has no neighbors there. The witnessed parameters are precisely the affine copy \((L-a)/b\). Different witness orbits give different affine copies. Indeed the mean of \(L\) is zero and its size is invertible in the field, so an affine map preserving \(L\) has zero translation, and its multiplier lies in \(L\). The four extra columns of \(J_9\) would witness the four triples in distinct affine copies, contradicting the finite-field polygon statement. Therefore the quotient is \(J_9\)-free.

For fixed \(\ell\), choose primes \(q\equiv1\bmod\ell\) through the prime number theorem in arithmetic progressions, avoiding the finite exceptional set and taking \(q\le\sqrt{\ell n+1}\) with \(q\sim\sqrt{\ell n}\). Padding the graph with isolates gives \(\operatorname{ex}(n;J_9)\ge(\sqrt\ell/2-o(1))n^{3/2}\) for all large \(n\). Since odd primes \(\ell\) are unbounded, the ratio for \(J_9\) goes to infinity. The other sixteen-edge patterns have the uniform larger-exponent lower bound stated above. This establishes the asserted lower bound at sixteen edges.


## Extensions at ten and eleven vertices

The classifications below give \(f(n;10,19)/n^{3/2}\to\infty\) and \(f(n;11,22)/n^{3/2}\to\infty\). These survive the correction to the upper bounds for \(f(n;10,18)\) and \(f(n;11,21)\). The strict adjacent comparisons do not follow.

For the lower bounds, every target bipartite pattern contains \(K_{3,3}\) or \(J_9\). A part of size at most two cannot support the required number of edges. A part of size three in either target has at most two holes and hence at least three full columns. For a part of size four, the opposite part has size \(b=6\) or \(7\), and the target size is \(3b+1\). If there is no full column, the maximum is \(3b\). One full column allows at most one column of each triple type without \(K_{3,3}\), hence gives at most \(4+12+2(b-5)=2b+6\le3b\) edges. Two full columns allow no triple and give at most \(2b+4\) edges. Three full columns contain \(K_{3,3}\).

At ten vertices the remaining split is \(5+5\), with six holes. If a row has at least three holes, delete it and a second row meeting any remaining hole if necessary. At most two columns then cover the remaining holes. This yields \(K_{3,3}\), as does the transposed argument. If two rows each have two holes, deleting both again leaves at most two columns needed. Thus each side of the hole graph has exactly one degree-two vertex and four degree-one vertices. If the two degree-two vertices are nonadjacent, delete the degree-two row and a degree-one row missing the degree-two column in the hole graph. This leaves three holes of which two lie in that degree-two column. Deleting two columns yields \(K_{3,3}\). If the degree-two vertices are adjacent, deleting the degree-two row leaves four holes forming a matching, so the remaining graph is \(J_9\).

At eleven vertices the remaining split is \(5+6\) with twenty-two edges. Without \(K_{3,3}\), \(\sum_j\binom{d_j}{3}\le2\binom53=20\) for the six column degrees \(d_j\). No degree can be five, as even the minimum for the five other degrees of total seventeen gives sum at least \(10+2\binom43+3\binom33=21\). The only possible degree lists are \(4,4,4,4,4,2\) and \(4,4,4,4,3,3\). In either case the missed rows of the degree-four columns are all distinct. If two miss the same row, any degree-four column missing another row yields \(K_{3,3}\) with them, and if all miss the same row any three yield \(K_{3,3}\). With five distinct missed rows, restrict to the neighborhood of a degree-four column. It is full there and each of the other four degree-four columns gives a different triple, yielding \(J_9\). With four degree-four columns, let \(x\) be the row none misses. Any degree-three column must miss \(x\), since otherwise its triple occurs in two degree-four columns as well, giving \(K_{3,3}\). Its other missed row \(a\) is the missed row of some degree-four column. Restrict to that column's neighborhood. The other three degree-four columns give three of the four triple types and the selected degree-three column gives the fourth. This again yields \(J_9\).

Nonbipartite patterns have quadratic lower bounds. Thus both target minimums, divided by \(n^{3/2}\), tend to infinity.


## Extensions at twelve and thirteen vertices

The following pattern exclusions hold in the same Füredi quotient for fixed odd prime \(\ell\) and sufficiently large characteristic. They establish exclusions for all bipartite patterns at \((k,\ell_{\mathrm{edges}})=(12,25),(13,28)\). The earlier strict adjacent comparisons were based on the withdrawn upper bounds.

The quotient is \(K_{3,3}\)-free. With a root witness and three branch parameters, two other witnesses would be distinct affine regular polygons carrying the same three points. Over the complex numbers the circumcircle and one vertex specify the polygon uniquely. The finite-characteristic transfer used above, with one normalized ratio and two witnesses, gives the same conclusion.

### Two more forbidden configurations in the quotient

Recall a consequence of the cyclotomic calculation that is slightly more general than the polygon statement. Suppose all line direction factors \((z_i-z_j)/(\overline z_i-\overline z_j)\) for a finite point set are in one coset of \(\mu_\ell\). Every four of its points with no collinear triple are concyclic. Indeed one normalizes \(0,1\) as above, and then the calculation only uses these factors and the noncollinearities.

**A root with five triples.** Consider a root witness on five branch points. The other five witnesses carry the triples whose complements are the edges of a fixed \(C_5\) on the branches. In complex root coordinates, every pair of points is contained in some prescribed triple. Consecutive complement edges give witness triples with two shared vertices, so all direction factors are in one coset of \(\mu_\ell\). If any four branches are concyclic, the two prescribed triples contained in those four have the same circumcircle. Their regular polygons coincide, which is impossible for distinct witnesses. Thus each of the five four-point subsets has a collinear triple. No line contains four branches, because it would contain two prescribed triples, both noncollinear. Three distinct collinear triples on five points are impossible under this restriction: their pairwise intersections have size at most one, so their union has size at least six. Yet at least three such triples are needed to cover the five four-point subsets, each triple being counted in only two of them. This forbids the configuration. For transfer, normalize one triangle edge and propagate along the consecutive witness triples sharing two points. Each new coordinate is specified by a choice of three distinct roots and the two previously specified points. This gives a finite list of algebraic configurations, so the same finite-prime exclusion as above applies.

**Two additional rows over a four-cycle of pairs.** The second configuration on twelve vertices has two columns \(F,E\) that see the same four branches \(c,d,f,e\), a branch \(a\) that sees \(F\), and four more columns. These four see \(a,b\) and respectively one of the pairs \(cd,df,fe,ec\). Work over the complex numbers and parametrize the affine line of row representatives with \(F\)-evaluation one so that \(E\) evaluates to the coordinate \(t\). The four shared branches are distinct points of \(\mu_\ell\) on the unit circle. Write \(r\) for the parameter of \(a\). The four prescribed triangles, together with the regular polygon at \(E\), place all line direction factors of these five points in the same coset. If the point \(r\) lay on the circle, the other four witnesses would coincide with \(E\). Otherwise \(r\) lies on at most two-point secants of the four shared branches. If those branches lay on three or more distinct lines through \(r\), one could select a triple on three different lines, and this triple together with \(r\) would be concyclic by the cyclotomic calculation. Hence the four shared branches lie on just two lines through \(r\), two points on each. The pairs \(cd,df,fe,ec\) cannot be collinear with \(r\) because each is witnessed together with \(a\). Thus the two pairs of points on the same lines must be \(\{c,f\}\) and \(\{d,e\}\), respectively denoted \(I,J\).

Normalize the four additional column representatives to have value one at \(a\). For \(i\in I,j\in J\) the affine witness function on the root line is \(1+B_{ij}(t-r)\). Its values at \(t_i,t_j\) are roots of unity, neither equal to one. Since \((z-1)/(\overline z-1)=-z\) for a root of unity \(z\ne1\), the ratio of the two values is a fixed \(\eta\in\mu_\ell\setminus\{1\}\), determined by the two lines through \(r\). Therefore
\[
 B_{ij}=\frac{\eta-1}{(t_j-r)-\eta(t_i-r)} .
\]
The four denominators form the vertices of a nondegenerate parallelogram. Its two side-direction factors have ratio \(\eta^{-1}\), since rotation by \(\eta\) multiplies the factor by \(\eta^2\), whereas the ratio of the original factors of the \(J\) line and the \(I\) line is \(\eta\). The ratio \(\eta^{-1}\) is neither \(1\) nor \(-1\), as \(\ell\) is odd. In particular the parallelogram is not a rectangle and its vertices are neither collinear nor concyclic. Inversion followed by multiplication by \(\eta-1\) preserves generalized circles, so the four coefficients \(B_{ij}\) are neither collinear nor concyclic.

In the chosen linear coordinates the root-neighbor row vectors are \((1,t)\), and the four extra columns have coordinates \((1-rB_{ij}, B_{ij})\) in the dual basis. A representative \((x,y)\) of \(b\) would have all four values \(x+(y-rx)B_{ij}\) in the roots of unity. If \(y-rx\ne0\), this makes the four coefficients concyclic, which is impossible. Otherwise \(x\) is a root of unity and \(b\) equals the orbit of \(a\). For finite-characteristic transfer, the parameters \(t_c,t_d,t_e,t_f\) are specified roots, \(r\) is specified by one triangle ratio and two of those roots, and the four normalized affine functions are specified by their values at \(r\) and one root each. Two distinct functions normalized at \(a\) are represented by linearly independent columns, so the coordinates of \(b\) are determined by its evaluations at two of them. All those evaluations are specified roots. This is again a finite set of equality tests in the cyclotomic field, with nonzero denominators, so excluding finitely many characteristics suffices.

### Pattern checks

On twelve vertices with twenty-five edges, a smaller bipartition part of size three gives \(K_{3,3}\), and size four gives \(K_{3,3}\) by the column count used in the ten- and eleven-vertex comparisons. In a \(5+7\) split, \(K_{3,3}\)-avoidance implies \(\sum_j\binom{d_j}{3}\le20\). No column can have degree five, since the other six have total degree twenty and the convex lower bound on the sum would be at least twenty-two. No column can have degree at most two, since the other six have total degree at least twenty-three and their sum alone would be at least twenty-one. Thus there are four degree-four columns missing distinct rows and three degree-three columns. The same restriction as in \(5+6\) above yields \(J_9\).

For the \(6+6\) split, the [exact finite census](scripts/check_twelve_vertex_census.py) leaves two types up to permutations of rows and columns after excluding \(K_{3,3}\) and \(J_9\) in either orientation. It sorts the columns as six-bit masks, tests every nondecreasing list of the right total degree, prunes any triple of columns meeting in at least three rows, and checks the four-row restrictions for a full column and all four triples. It finds the two mask lists
\[
 (15,23,43,51,60,61),\qquad (15,23,43,53,57,62).
\]
The first is the configuration with \(F,E\) and the four-cycle of pairs, when bit positions from low to high correspond to \(a,b,c,d,e,f\). The second contains the root with five prescribed triples: take the last column as root on \(b,c,d,e,f\); the five triples seen by the other columns have missing pairs forming a cycle on these five branches. Thus every twenty-five-edge bipartite pattern is excluded by the quotient.

On thirteen vertices with twenty-eight edges, a vertex of degree at most three can be dropped, leaving a twelve-vertex graph with at least twenty-five edges. Otherwise any bipartite pattern has split \(6+7\), since a part of size at least eight with minimum degree four would require at least thirty-two edges. All seven columns have degree four. Regard the two missing rows in each column as an edge of a seven-edge multigraph on the six rows. Avoiding \(K_{3,3}\) means no three vertices contain three of these edges. A repeated edge would have to be a double edge isolated on its endpoints, leaving at most four edges on the other four vertices: a remaining repeated edge would also be isolated, and if all remaining edges are simple use Mantel. Thus the multigraph is a simple triangle-free graph. If it is bipartite it has a dominating edge, meaning an edge whose endpoints' neighborhoods cover all six rows. In sizes \(2+4\) this joins a degree-four vertex and a degree-two vertex, and in sizes \(3+3\) it joins a full vertex on each side. Sizes \(1+5\) cannot support seven edges. Restricting to the four rows outside the hole edge of a dominating pair gives \(J_9\): that column is full, and each of the four outside rows has a hole edge to the dominating pair, which supplies its own omitted triple. If the hole graph is nonbipartite it consists of a \(C_5\) and the sixth vertex connected to two nonadjacent cycle vertices. In the original pattern take as root row the sixth vertex, which sees exactly the five columns of the cycle edges. Each of the other rows misses the two consecutive cycle-edge columns incident to it, so the five witnessed triples on the root neighborhood have complements forming a \(C_5\). This is the first forbidden configuration above.

Consequently the same fixed-prime quotients supply \((\sqrt\ell/2-o(1))n^{3/2}\) lower bounds at both larger sizes, while nonbipartite patterns have quadratic lower bounds. Taking \(\ell\) arbitrarily large proves both strict comparisons.


## Cyclotomic exclusion of thirty-one-edge bipartite patterns at fourteen vertices

For every sufficiently large odd prime \(\ell\), the order-\(\ell\) Füredi quotient in sufficiently large characteristic avoids every bipartite graph with fourteen vertices and thirty-one edges. The characteristic exclusions may depend on \(\ell\). This is a construction exclusion at the \(n^{3/2}\) scale. It does not provide the upper bound needed for the \(30\to31\) comparison.

If a pattern has a vertex of degree at most three, delete it and apply the earlier thirteen-vertex exclusion at twenty-eight edges. Otherwise both bipartition parts have size seven. Write columns as seven-bit masks on the row labels \(a,\ldots,g\) in that order. The possible column degree lists are \((7,4,4,4,4,4,4)\), \((6,5,4,4,4,4,4)\), and \((5,5,5,4,4,4,4)\). The [complete census and square-cycle verifier](scripts/check_fourteen_vertex_square_cycles.py) enumerates the masks with row degrees at least four and excludes \(K_{3,3}\), \(J_9\), and the root with five triples whose omissions form a five-cycle, in either orientation. It finds eighteen remaining types up to exchanging the parts or permuting vertices.

### The square-cycle test

For a proposed copy, let \(z_{ij}\in\mu_\ell\) be every prescribed edge evaluation, with vectors chosen in the two-dimensional space of the quotient. Any two distinct row vectors are nonproportional, since their row labels share a neighbor, and proportional vectors with two root-of-unity evaluations at that neighbor would be the same orbit. The same applies to column vectors. Therefore, for each complete square on row pair \(P=\{i,k\}\) and column pair \(Q=\{j,l\}\), the determinant
\[
 D_{PQ}=z_{ij}z_{kl}-z_{il}z_{kj}\ne0
\]
factors as the determinant of the two row vectors times the determinant of the two column vectors. Order both pairs consistently. On a cycle of the bipartite graph whose nodes are the row pairs and column pairs and whose edges are the complete squares, the products of \(D_{PQ}\) on alternate edges agree.

We can impose these identities over the complex numbers without needing to lift any individual quotient vertex vector. For fixed \(\ell\), the finitely many choices of the prescribed roots give finitely many algebraic-integer differences of the two products. Exclude the rational primes dividing the norm of any nonzero difference. Hence every identity holding in the finite-field copy also holds for the corresponding complex roots. The determinants remain nonzero, since the two diagonal monomials in each are different roots. It suffices to consider fundamental cycles for a spanning forest of this square graph.

Write the two diagonal products as \(\zeta^u,\zeta^v\), and put \(s=u+v\) and \(\delta=u-v\ne0\) modulo \(\ell\). The ratio of the determinant to its conjugate is \(-\zeta^s\), so each cycle yields a homogeneous linear equation equating the alternating sums of \(s\). The absolute value is \(|1-\zeta^\delta|\). The [prime-conductor circular unit basis](https://www.math.muni.cz/~bulik/publikace/Washington_group.pdf#page=2) gives multiplicative independence of \(|1-\zeta^j|/|1-\zeta|\) for \(2\le j\le(\ell-1)/2\). Both alternating sides have the same number of factors, so their multisets of \(\delta\) modulo sign must agree. When the multiset agreement is known, there is also a sign check. In
\[
 \zeta^u-\zeta^v=\zeta^{s/2}\bigl(\zeta^{\delta/2}-\zeta^{-\delta/2}\bigr)
\]
the powers \(1/2\) mean modular division by two, so each negated match in the \(\delta\)'s changes the sign. The total parity of negated matches across a cycle must be even.

These checks are finite exact linear branching. Normalize edge exponents to zero on a spanning tree of the original pattern by independently scaling the row and column representatives by roots of unity. Take the span of the phase equations over \(\mathbb Q\). At a branch, reduce every \(\delta\) modulo the current span. A zero contradicts nonvanishing. On a cycle, cancel matches of equal reduced forms up to sign. If no forms remain, the sign parity must hold, using a consistent choice of sign for each resulting form class. Otherwise select an unmatched form on one side and branch on its equality to each remaining opposite form with either sign. Each branch increases the rank, because cancellation removed all matches already implied by the equations. A modular solution must follow at least one branch. The rational reductions and tests are valid over every sufficiently large \(\ell\): the finite tree of integer relations and its rational reductions exclude only finitely many primes dividing nonzero numerators or denominators. The program excludes sixteen types and leaves the following two.

### Two geometric exclusions

For \((15,23,43,89,101,115,126)\), root at the last column. The six root-neighbor parameters are \(b,c,d,e,f,g\), and the other witnessed sets are \(bcd,bce,bdf,deg,cfg,befg\). The witnessed triples place all fifteen chord factors in one coset of \(\mu_\ell\). Normalize the witness on \(b,e,f,g\) so these four parameters are unit roots. Neither \(c\) nor \(d\) can lie on the unit circle, since then its witnessed triple with two of the four roots uses the same polygon as that four-point witness. By the earlier cyclotomic four-point calculation, any three of the four roots on different lines through \(c\), together with \(c\), would be concyclic. Thus \(c\) is a diagonal point of the quadrangle, an intersection of two opposite chords. The same holds for \(d\), and they are distinct.

The three diagonal points form a self-polar triangle for the unit circle. One elementary verification sends the four quadrangle vertices to the three coordinate points and \((1,1,1)\) in projective coordinates. The conic has equation \(A xy+B xz+C yz=0\) with \(A+B+C=0\), and the diagonal points \((1,1,0),(1,0,1),(0,1,1)\) are pairwise orthogonal for its polar form. Therefore the line through \(c,d\) is polar to the third diagonal point \(t\).

Write \(A,B\) and \(C,D\) for the pairs of roots on the two chords that meet at \(t\). In complexified projective coordinates write \(t=(z,\bar z,w)\), with \(w=1\) if finite and \(w=0\) if infinite. The point can be represented with \(z\ne0\): the center lies on no chord of the odd regular polygon. The polar line has normal \(z\), so the factor of the line through \(c,d\) is \(-z/\bar z\). Since every chord factor is in \(-\mu_\ell\), putting \(\eta=z/\bar z\) gives \(\eta\in\mu_\ell\). For \(w=1\), the two chord equations \(z+AB\bar z=A+B\) and \(z+CD\bar z=C+D\) yield
\[
 \eta A+\eta B+CD A+CD B
 =\eta C+\eta D+AB C+AB D .
\]
The multisets agree by the prime-order cyclotomic polynomial. The distinctness of \(A,B,C,D\) forces \(\eta A,\eta B\) to match \(AB C,AB D\), so \(\eta=AC=BD\) or \(\eta=AD=BC\). Reflection \(u\mapsto\eta\overline u\) pairs the endpoints across the two chords. The two chords joining mirror partners are parallel, making one of \(c,d\) infinite, a contradiction. For \(w=0\) the first homogeneous chord equation gives \(\eta=-AB\), outside \(\mu_\ell\), already a contradiction.

For \((15,31,51,101,106,118,121)\), root at the column whose mask is \(118\). Its five parameters \(b,c,e,f,g\) have witnessed triples \(bce,bef,cfg,bfg,efg\). Again every pair factor belongs to one coset. A four-set containing two witnessed triples cannot be concyclic, so it must contain a collinear triple. The set \(befg\) forces \(beg\) collinear. In \(bcfg\), the triple \(bcg\) would then make \(bce\) collinear, so \(bcf\) is forced. In \(cefg\) the only possibilities are \(cef,ceg\); together with \(bcf\) or \(beg\), respectively, either would make \(bce\) collinear. This contradicts the witnessed triple \(bce\).

The two geometric arguments transfer for fixed \(\ell\) by the earlier finite-prime procedure. For the first pattern, normalize the four-point witness to unit roots, then determine \(c,d\) by the witnessed triples sharing two already specified roots. For the second, the overlap chain of witnessed triples sharing two points specifies all five parameters after an initial affine normalization. All coordinate and witness tests take values in a fixed finite list of cyclotomic numbers, so excluding the rational primes dividing the relevant nonzero norms suffices.

## Exact ratio certificates for the eight-vertex subgroup constructions

Use the Füredi quotient of \(\mathbb F_q^2\setminus\{0\}\) by a multiplicative subgroup \(H\le\mathbb F_q^*\) of index greater than two, and write \(L=(H-1)\setminus\{0\}\). For \(t\notin\{0,1\}\) let \(D_t=\{x\in L:tx\in L\}\). Then the graph contains \(J=K_{4,4}-e\) exactly when some distinct \(t,u\notin\{0,1\}\) satisfy
\[
 |D_t|\ge3,\qquad |D_t\cap D_u|\ge2.
\]
For \(F=K_{4,4}-M_2\), the corresponding condition is that \(D_t,D_u\) meet and neither contains the other. To see necessity, root at a full column, parametrize its neighbor representatives \((1,s)\), and normalize two full rows to parameters \(0,1\). Any other column seeing both is represented by \((1,x)\) with \(x\in L\), and it sees row \(t\) exactly when \(x\in D_t\). The remaining two rows and three columns give the respective conditions. Conversely use those parameters as rows, the root \((1,0)\), and the three required columns \((1,x)\). Choose a scalar \(\gamma\) whose square is outside \(H\) and multiply all rows by \(\gamma\) and columns by \(\gamma^{-1}\). This preserves the pairings and separates row and column orbits by their first coordinates.

One consequence is the unconditional obstruction
\[
 |H|\le (4/\sqrt7+o(1))\sqrt q
\]
for \(J\)-free subgroup quotients. Write \(m_t=|D_t|\) and \(Q_2=|\{t:m_t=2\}|\). If \(m_t\ge3\), then for any distinct \(x,y\in D_t\), \(r=y/x\) has \(m_r=2\). It has at least two witnesses \(x,tx\), and a third would give another \(u\notin\{0,1,t\}\) with \(x,y\in D_u\). For each ratio \(r\) of multiplicity two, there are only two directed assignments of these two witnesses to \(x,tx\). Therefore \(\sum_{m_t\ge3}m_t(m_t-1)\le 2Q_2\). For every nonnegative integer \(j\),
\[
 j\le 16/7+\tfrac17\bigl(j(j-1)\mathbf1_{j\ge3}-2\mathbf1_{j=2}\bigr).
\]
Summation over \(t\notin\{0,1\}\) bounds \((|H|-1)(|H|-2)\) by \(16(q-2)/7\).

### Two fixed-ratio quotients that cannot improve the fifteen-edge lower bound

Let \(r\) be an odd prime power and \(k=\mathbb F_{r^2}\), with conjugation over \(\mathbb F_r\). The quotients over \(k^2\) with
\[
 |H|=\tfrac32(r+1)\quad(r\equiv1\bmod3),\qquad
 |H|=\tfrac43(r+1)\quad(r\equiv5\bmod12)
\]
contain \(J\) for sufficiently large \(r\) outside finitely many characteristics. Their unthinned coefficients would be \(\tfrac12(3/2)^{2/3}\) and \(\tfrac12(4/3)^{2/3}\), respectively. Neither can supply a larger \(J\)-free construction as stated.

Take \(t\in\mathbb F_r\setminus\{0,1,1/2\}\) and seek \(A_i,V_i=1+t(A_i-1)\) in \(H\) for \(i=1,2\), with \(A_i\notin\mathbb F_r\) and distinct prescribed norms, the first being \(1\). Then the two conjugate pairs give four distinct elements of \(D_t\) by subtracting one. Also \(1+(1-t)(A_1-1)=A_1\overline{V_1}\) because \(N(A_1)=1\). Thus the first pair occurs in \(D_{1-t}\) as well.

**The \(3(r+1)/2\) subgroup.** It contains \(\mu_3\subset\mathbb F_r^*\), and its intersection with the norm-one group is that group's squares. Fix \(w\in\mu_3\setminus\{1\}\). Prescribe \(N(A)=c^2\), \(N(V)=b^2\) for \((c,b)=(1,w),(w,1)\). The trace \(T\) of \(A\) is determined by
\[
 T=\frac{b^2-(1-t)^2-c^2t^2}{t(1-t)} .
\]
Let \(P=b^2-(1-(1+c)t)^2\), \(Q=b^2-(1-(1-c)t)^2\) and \(R=(b+1-(1+c)t)(b+1-(1-c)t)\). The requirements are
\[
 \chi(PQ)=-1,\quad \chi(Pc\,t(1-t))=1,\quad \chi(Rb(1-t))=1.
\]
The first is the nonsquare discriminant test for \(A\) to have two nonreal conjugate values. For the other two, a norm-one element \(z\ne-1\) is a square in the norm-one group exactly when its trace plus two is a nonzero square in \(\mathbb F_r\). In one direction use the trace of a square root; in the other divide \(1+z\) by a square root of its norm. Apply this test to \(A/c\) and \(V/b\); their trace-plus-two values are \(P/[ct(1-t)]\) and \(R/[b(1-t)]\).

For \((c,b)=(1,w)\), the three equations prescribe the signs of \(t,w-1+2t,w+1-2t\) once the sign of \(1-t\) is fixed, since \(Q=w^2-1\) is constant. For \((w,1)\), the equations prescribe the sign of \(1-t\), then the signs of \(2-(1+w)t\) and \(2-(1-w)t\). Indeed \(PQ=(1-w^2)t^2 R\) for this pair and \(R\) is the product of the latter two linear factors. The resulting six linear factors have distinct roots in sufficiently large characteristic. Over the complex numbers the two extra roots \(2/(1\pm w)\) have absolute values greater than one and are distinct, whereas \(0,1,(1\pm w)/2\) are distinct and have absolute values at most one. The Weil bound after expansion of the six sign indicators gives \(r/64+O(\sqrt r)\) successful \(t\). This yields the claimed pairs. The sign test also gave at least ten parameters in each of ten sample prime fields between 1009 and 1117, including both residues \(1,7\bmod12\).

**The \(4(r+1)/3\) subgroup.** It contains \(\mu_4\subset\mathbb F_r^*\), and its intersection with the norm-one group is that group's cubes. Fix \(i\in\mathbb F_r\) with \(i^2=-1\), and prescribe the same norm equations with \((c,b)=(1,i),(i,1)\). Impose that \(A/c\) and \(V/b\) have cube roots of norm one. These are equations over \(\mathbb F_r\), using the two real coordinates of each quadratic extension element and adjoining the four norm-one cube roots as variables.

The resulting curve, after discarding finitely many points, is geometrically irreducible. Over the algebraic closure, split the norm into two conjugate coordinates, whose product is the specified norm. The two \(A\) equations give quadratic extensions of the rational function field in \(t\) with discriminants \(T^2-4c^2\) for the displayed \(T\). Their simple branch sets are \(\{(1+i)/2,(1-i)/2\}\) and \(\{1+i,1-i\}\), respectively, so they are independent outside finitely many characteristics. Let \(f_1,g_1,f_2,g_2\) denote the first split coordinates of \(A_1/c_1,V_1/b_1,A_2/c_2,V_2/b_2\). On the biquadratic function field they are independent modulo cubes. At the geometric places over \(t=0\), \(f_1\) has valuations \(1,-1\) and the other three have zero valuation, so any cube relation has first exponent zero modulo three. At \(t=1\), \(f_1,g_1\) have equal valuations \(1,-1\) on their two branches, and \(f_2,g_2\) also have equal valuations \(1,-1\) independently. The four sign combinations force the exponent of \(g_1\) and the sum of the exponents of \(f_2,g_2\) to vanish modulo three. At infinity \(f_2\) has valuation zero and \(g_2\) has valuations \(1,-1\), forcing its exponent to vanish. For these valuation checks, \(A_1\) has a simple pole or zero at both \(0\) and \(1\), and \(A_2\) has one at \(1\) but is finite and nonzero at \(0,\infty\). At infinity \(A_2\) tends to \(1\) or \(-1\), giving a simple zero or pole for \(1-t+tA_2\) by its constant nonzero norm. All the indicated places are unramified in the two quadratic extensions.

The four Kummer adjunctions thus give a field of degree \(3^4\) over that biquadratic field. This is the function field of the split equations defining the norm-one cube roots. It proves the claimed geometric irreducibility on the open set where the constraints are nondegenerate. The fixed-degree Lang–Weil estimate gives an \(\mathbb F_r\)-point on that open set for all sufficiently large \(r\), and the resulting two conjugate pairs satisfy the ratio certificate. The proof applies to the full quotient and leaves arbitrary selective edge thinning unresolved.



### Fixed ratios in odd characteristic

More generally, fix coprime integers \(g\ge3\) and \(m\ge1\). For odd \(r\equiv1\bmod g\) with \(m\mid r+1\), use the subgroup of order \(g(r+1)/m\) in \(\mathbb F_{r^2}^*\). In all sufficiently large fields outside finitely many characteristics this quotient contains \(J\). Its intersection with the norm-one group is the group of \(m\)-th powers there, and it contains \(\mu_g\) in the ground field. Take \(w\in\mu_g\) of order greater than two, and the same two pairs \((c,b)=(1,w),(w,1)\).

The geometric Kummer proof for the \(4/3\) case extends to \(m\)-th roots. Over the rational function field in \(t\) the two quadratic branch sets are \(\{(1+w)/2,(1-w)/2\}\) and \(\{2/(1+w),2/(1-w)\}\). They are disjoint in characteristic zero, since the first set has modulus less than one and the second greater than one. They are also disjoint from \(0,1,\infty\). The valuation argument at \(0,1,\infty\) remains valid: at \(0\) only \(f_1\) has nonzero valuations; at \(1\) the signs on the two quadratic factors vary independently; at infinity \(f_2\) is finite and nonzero and \(g_2\) has valuations \(1,-1\). It proves independence modulo every odd prime.

For independence modulo two, the same valuations at \(0,\infty\) first eliminate \(f_1,g_2\), and those at \(1\) leave only the candidate relation \(g_1 f_2\). For a norm-one function \(z\), the identity \((1+z)^2=z(2+z+\overline z)\) identifies its square class with that of its trace plus two. Hence over the algebraically closed constant field, \(g_1 f_2\) has the square class of
\[
 (w+1-2t)\bigl(2-(1+w)t\bigr).
\]
The denominator from the two trace-plus-two expressions is a square. This polynomial has one simple root in each of the two disjoint quadratic branch sets. Its class in the rational function field is neither trivial, nor the class of either discriminant, nor their product. It is therefore still nonsquare in the biquadratic extension. This proves independence modulo two as well. Independence modulo all prime divisors of \(m\) implies independence modulo \(m\), by repeatedly dividing exponents by the corresponding prime in any putative relation, with constant roots of unity themselves powers in the algebraically closed field.

The norm-one \(m\)-th root equations thus have a geometrically irreducible component dominating the parameter line, with fixed degree for fixed \(g,m\). Lang–Weil gives rational points away from the excluded parameters for large \(r\). This produces the two conjugate pairs for the exact ratio certificate. The remaining case \(g=2\) with ratio greater than one has \(m=1\) and is excluded by the subgroup-size bound. Any subgroup of \(\mathbb F_{r^2}^*\) with fixed reduced ratio \(|H|/(r+1)=g/m>1\) has \(g\mid r-1\) and \(m\mid r+1\), so all fixed increases in this construction are covered in the stated characteristics. The argument does not establish a uniform exclusion when \(g,m\) grow with \(r\).

The bound is also uniform for moderately growing denominators. Outside a finite set of odd characteristics, a \(J\)-free quadratic subgroup quotient with \(|H|/(r+1)=g/m>1\) in lowest terms must satisfy \(m>\tfrac14 r^{1/8}\) for large \(r\). To choose \(w\), avoid \(w=\pm1\) and coincidences among the four branch points and \(0,1,\infty\). These are exclusions of bounded total polynomial degree in \(w\), so for large \(g\) there is always an allowed element of \(\mu_g\). For the finitely many smaller \(g\), choose a primitive \(w\) and exclude the finitely many characteristics of collisions. This gives one fixed exceptional set of characteristics. The cover of the \(t\)-line has degree \(4m^4\), with possible branch points only at \(0,1,\infty\) and the four roots of the two quadratic discriminants. Indeed the norm equations make \(f_1,g_1,f_2,g_2\) finite and nonzero at all other finite parameters before the Kummer adjunction. Since the characteristic does not divide \(2m\), Riemann–Hurwitz bounds the genus of the smooth projective cover by \(1+10m^4\). The Hasse–Weil estimate leaves an \(\mathbb F_r\)-point after removing the at most \(32m^4\) points over the branch parameters and \(1/2\), if \(m\le r^{1/8}/4\) and \(r\) is large. This strengthens the obstruction without any conclusion about denominators of larger order.

The finite characteristic exclusion in this uniform statement can be removed within odd characteristic. For \(g\ge7\), the only bad choices of \(w\) for the distinct-branch proof are \(w\in\{1,-1,3,-3\}\) or \(w^2=-3\), at most six elements. For \(g=5\), the latter exclusions consist of at most two opposite pairs besides \(1,-1\), and each opposite pair contains at most one fifth root. For \(g=3,6\), choose a primitive cube root. Outside characteristic seven, there is an allowed choice: a primitive cube root can be \(3\) only in characteristic thirteen, where the other cube root is allowed; it can be \(-3\) or satisfy \(w^2=-3\) only in characteristic seven. For \(g=4\), a primitive fourth root is allowed except in characteristic five.

In characteristic seven for \(g=3,6\), take \(b=2,c=1\) in the first pair and \(c=4,b=1\) in the second. Both constants \(2,4\) have order three. The branch sets in the two quadratic equations are \(\{3,5\}\) and \(\{4,6\}\), and all valuation and square-class tests apply with these different constants. In characteristic five for \(g=4\), take \(w=2\). The two branch sets \(\{2,4\},\{3,4\}\) are distinct though they meet. The quadratic extensions are still independent and the valuation tests work modulo every odd prime. Here \(m\) is odd by coprimality with \(g=4\), so the square-class test is unnecessary. Thus for all sufficiently large odd \(r\), a subgroup quotient with ratio \(g/m>1\) in lowest terms can avoid \(J\) only if \(m>r^{1/8}/4\).


## Retained-cone comparison with up to order \(q^{19/6}\) old-edge edits

For sufficiently small absolute \(c>0\), the strict retained-cone comparison at order \(q^3\) tolerates up to \(c q^2\) deleted old labels, \(c q^{19/6}\) deletions of edges between surviving old labels, and arbitrary additions. Here \(q\) is in the odd-field range of the antipodally decorated tangent comparator. This is a strict comparison for the specified edit class. The argument separates missing point-line incidences from whole deleted points.

### A large projective pencil with missing incidences

In the projective closure of an affine plane of order \(q\), take \(m\ge c_0 q\) distinct lines, where \(c_0>0\) is fixed. Remove a common set of at most \(r\le\eta q\) affine points and at most \(k\le\kappa\sqrt q\) further incidences per line. Suppose each line has at most one affine point at which it and some other line both retain their incidences. For sufficiently small \(\eta,\kappa>0\), all but \(O(\sqrt q)\) lines are concurrent, possibly at infinity.

In fact let \(M\) be the largest projective concurrency. The common erased points on the lines account for at most \(r+m\sqrt r\) erased incidences: if a point has multiplicity \(u\), use \(u\le1+\sqrt{u(u-1)}\) and \(\sum u(u-1)\le m(m-1)\). Counting the infinity incidence on each line as erased, the total erasures are at most \(E=m(k+1)+r+m\sqrt r\). Every pair of lines meets, and at most \(m(M-1)/2\) pairs meet at points with both incidences retained. Each removed incidence accounts for at most \(M-1\) other pairs. Thus
\[
 \binom m2\le (M-1)(m/2+E).
\]
In particular \(M\ge C\sqrt q\), for an arbitrarily large fixed \(C\) if \(\eta,\kappa\) are small enough.

Use a pencil with \(M\) lines and let \(s=m-M\). Outside the center, at most \(E'=Mk+r\) affine points on the pencil correspond to a deleted pencil incidence or a common erased point. Each outsider line meets the pencil lines at distinct points. Excluding the infinity point, its own missing incidences and the at most one live intersection, it must meet at least \(M-k-2\) of the \(E'\) points. Any two outsider lines meet once, so counting pairs through these points gives at most \(E'+s\sqrt{E'}\) outsider incidences to them. As \(k+2+\sqrt{E'}\le M/2\) for the stated constants, \(s\le2E'/M=O(\sqrt q)\). This proves the pencil assertion.

### Planarity and containment with two loss thresholds

Write \(A\) for the full cone, \(X\) for the removed old labels, \(R\) for the deleted old edges between survivors, and \(l(x)\) for the degree of \(x\) in \(R\). First assume no old edges have been added and \(l(x)\le q^{7/6}\) at all survivors. Keep the earlier set \(B_X=\{b:|N_A(b)\cap X|>\eta q\}\), and let \(E=\{x:l(x)>\kappa\sqrt q\}\) among the survivors. For a new neighborhood \(S\) and retained root \(a\), use the surviving slice \(S_a=S\cap N_{A-R}(a)\), with only retained vertices understood. Put \(S_a^*=S_a\setminus E\). If \(t=|S_a^*|\ge q/2\) and at least \(t/5\) of its points are outside \(B_X\), then the **whole** slice \(S_a\) is planar in the old chart.

At any \(ab\) with \(b\in S_a^*\setminus B_X\), discard \(b\) and its original unit circle \(C_b\) from \(S_a^*\). In the point-line chart each other column loses at most \(k=\kappa\sqrt q\) incidences. The old labels removed and the losses on the edges to \(b\) together erase at most \(\eta q+k\) whole affine points. Any line having two distinct live intersections would give \(F\), by taking it as the second full column with \(b\). The line labels were discarded if adjacent to \(b\) in the full graph, so the incidence rows are distinct from the chosen column labels. If at least \(t/4\) columns remain, the large pencil assertion gives a line or circle \(D_b\) through \(b\) in the chart of \(N_A(a)\), with all but \(O(\sqrt q)\) points of \(S_a^*\) lying on \(C_b\cup D_b\). There is at most one failing \(b\), since two distinct unit circles could not both contain more than \(3t/4-1\) points. The passing pairs of components intersect pairwise: four distinct components could cover at most eight common points, whereas each passing pair omits only \(O(\sqrt q)\) points of \(S_a^*\). There are more than three distinct unit circles among the passing choices. Thus all pairs share a component \(D\). Two distinct other components suffice to show that all but \(O(\sqrt q)\) points of \(S_a^*\) lie on \(D\). Consequently there are \(\Omega(q)\) choices of \(b\) on \(D\) outside \(B_X\), and \(\Omega(q)\) pencil columns \(u\in S_a^*\cap D\).

To exclude an outsider \(z\in S_a\setminus D\), take such \(b\) as full column in its chart. For each \(u\) on \(D\) other than \(b\) and the at most two points of \(D\cap C_b\), intersect the line of \(u\) with the line of \(z\). These intersections are distinct as \(u\) varies, with at most one at infinity. For each choice of \(b\), removing points of \(X\) and broken \(xb\) incidences still leaves \(\Omega(q)\) intersections \(x\). There are \(\Omega(q^2)\) such pairs \((b,u)\). If a fixed deleted edge \(xz\) breaks an intersection, the choices of \(b\) belong to \(N_A(x)\cap D\). This contains at most two points: \(N_A(x)\cap N_A(a)\) is a line or circle in the chart (or has size at most two), and cannot coincide with \(D\) since \(x\) sees \(z\) in the original cone. The chart intersection rules exclude \(x=a\). There is at most one \(u\) giving a particular \(x\) for fixed \(b\). Thus broken \(xz\) incidences remove at most \(2l(z)\) pairs. For a deleted \(xu\), the same bound of two choices of \(b\) holds since the original edge \(xz\) is present. In total the broken \(xu\) incidences remove at most \(2\sum_{u\in S_a^*\cap D}l(u)=O(q^{3/2})\) pairs. As \(l(z)\le q^{7/6}\), some \(b\) has at least two surviving intersections, giving \(F\). This proves the slice assertion including the high-loss points.

For the global step, discard as exceptional the high neighborhoods with at least \(\epsilon q^2\) points in \(E\) or at least \(q^2/10\) in \(B_X\), with \(\epsilon>0\) sufficiently small. Since \(|E|\le2|R|/(\kappa\sqrt q)=O(cq^{8/3})\), the number of the first type is \(O(q^{2/3})\). Indeed if \(b\) such neighborhoods each send \(\epsilon q^2\) edges to \(E\), count four-neighbor sets in the part of size \(b\) through vertices of \(E\). The \(K_{4,4}\)-free bound gives at most \(3|E|+3^{1/4}b|E|^{3/4}\) such cross edges, using the fourth moment of the degrees minus three. For sufficiently small \(c\), the second term is less than \(\epsilon q^2 b/2\). The \(B_X\) exceptions still number \(O(1)\) by the previous four-set count.

For a remaining high \(S\), apply the earlier hyperplane argument to \(S^*=S\setminus E\). The full-cone variance estimates are unchanged. The total lost incidences into \(S^*\) from all roots are at most \(k|S^*|=O(q^{5/2})\), so \(O_\epsilon(q^{3/2})\) additional roots suffice to exclude slices losing more than \(\epsilon q\) points. The regular slices have at least \((1-3\epsilon)q\) points, at least \(q/2\) outside \(B_X\), and are planar. In the second and third moment argument for a test set \(T\subseteq S^*\cap H\) of size \(O(q)\), at most \(k|T|=O(q^{3/2})\) further roots lose any tested incidence. Thus the same argument, with \(\rho=16\epsilon\), gives a hyperplane \(H\) containing all but \(\rho q^2\) of \(S^*\).

If \(z\in S\setminus H\), test the slice using \((S^*\cap H)\cup\{z\}\). The set \(W=(S^*\cap H)\setminus B_X\) has size at least \((9/10-2\epsilon-\rho)q^2\). The previous codegree calculation gives \(\Omega(q^2)\) roots in \(N_A(z)\) with at least \(3q/5\) neighbors in \(W\), since the average is at least \((9/10-2\epsilon-\rho+o(1))q\) and the intersection has size at most \(2q\). The old cone variance bound for \(S^*\) permits excluding \(O_\epsilon(q^2)\) roots globally with slice size exceeding \(2q\), but that error need not be used here: in this trimmed test the full slice is already at most \(2q+1\) by the affine-plane intersection bound. The total old incidences lost into \(W\) are at most \(k|W|\). Hence all but \(O(q^{3/2})\) roots lose fewer than \(q/10\) of these incidences. At most \(l(z)\le q^{7/6}\) roots lose the edge to \(z\), and at most \(|X|\) are unavailable as old labels. For small \(c\) there is a surviving root with at least \(q/2\) surviving points in \(W\). The local planar slice assertion applies and contradicts \(z\notin H\). We obtain exact containment of \(S\), including all high-loss points. The same argument as before excludes a retained isotropic representative, by applying the local slice assertion to its own slice after losing at most \(q^{7/6}\) old incidences. Homogeneous hyperplanes still account for only \(O(q)\) additional exceptions.

### Charging obstructed internal links

For high, nonexceptional added vertices write \(N_0(v)\) for their ideal old neighborhoods, with at most three representatives of each type. Except for the reciprocal-norm pairs and allowed isotropic incidences in the previous proof, an internal edge must have at least \(c_1q^3\) deleted old edges in the bipartite link between its two ideal neighborhoods, for an absolute \(c_1>0\).

For the domino certificate, the full link has \(\Omega(q^4)\) four-cycles, each edge meets \(O(q)\) cycles, and the link has maximum degree \(O(q)\) after the same exclusion of isotropic representatives. The \(\epsilon q^2\) neighborhood omissions and a small constant times \(q^3\) old deletions therefore preserve the certificate. For the nonisotropic perpendicular-secant certificate, if fewer than \(c_1q^3\) edges are deleted, additionally discard vertices having more than \(\xi q\) lost incidences to the opposite ideal neighborhood, for small fixed \(\xi>0\). The number discarded on each side is at most \(2c_1q^2/\xi\), so the conic counts and the \(\Omega(q^3)\) surviving candidate perpendicular pairs still apply with a small increase in the omitted fraction. Each lost central old edge excludes at most two candidate pairs. The final conic choices each have \(\Omega(q)\) candidates, and the trimmed endpoints have only \(\xi q\) losses each into the relevant opposite neighborhood. This preserves the certificate. Likewise a failure of the at-most-one-neighbor rule for an isotropic group requires \(c_1q^3\) deleted link edges, since the ideal link of \(\Theta(q^3)\) edges and maximum degree \(O(q)\) still supplies the minimum-degree witness after those losses and the stated omissions. For all these arguments choose \(\epsilon,\xi,c_1\) sufficiently small in the indicated order. Regard failed representative pairs as exceptional internal incidences, with bounded multiplicity per representative pair.

To bound these exceptional incidences, let \(d(x)\) count ideal neighborhoods containing old \(x\), with representative multiplicity. There are \(O(q^2)\) representatives. Then \(\sum_x d(x)^3=O(q^6)\). A triple of independent representatives gives at most two common old neighbors by the affine line bound. A dependent triple of distinct representatives with solvable pairing equations is affinely collinear, and there are \(O(q (q^2)^2)\) such triples with at most \(2q\) possible old neighbors each. For the repeated-representative terms use the same pair cap \(2q\) for independent pairs, zero for distinct proportional representatives, and the old-degree bound \(O(q^2)\) for a single representative. Consequently the total lost-link charge is bounded by
\[
 \sum_{\{x,y\}\in R} O(d(x)d(y))
 \le O\!\left(\sum_x l(x)d(x)^2\right)
 \le O\!\left(q^4(\max l)^{2/3}|R|^{1/3}\right)
 =O(q^{35/6}).
\]
Here the middle inequality is Hölder, and we have used \(\max l\le q^{7/6}\), \(|R|\le c q^{19/6}\). Dividing by \(c_1q^3\) gives \(O(q^{17/6})=o(q^3)\) exceptional internal edges, even including violations of the at-most-one rule.

All remaining edge counts in the earlier comparison are unchanged. The degree bound for arbitrary new neighborhoods still gives a uniform \(o(q^2)\) upper excess above \(q^2-q\): the extra old loss is \(O(q^{19/6})=o(q^4)\), and the old-label deletion incidence bound is unchanged. The \(O(q)\) exceptional high vertices therefore cost only \(o(q^3)\) cross and internal excess. The new exceptional internal edges above also cost \(o(q^3)\), leaving the strict margin of order \(q^3\).

Finally move out every old label losing more than \(q^{7/6}\) old incidences, adding \(O(cq^2)\) labels to the new set. For originally added old-to-old edges use the earlier retained-core edit bound with the originally removed labels represented as isolated. Its loss parameter is \(O(cq^4+cq^{19/6})\), so \(O(cq^2)\) further moved labels account for all but \(O(cq^2)\) such additions. Delete the latter edges inside the retained core while carrying out the comparison and absorb them into its strict margin. This proves the edit bound after decreasing \(c\) if necessary.


## Retained-cone comparison with up to order \(q^{27/8}\) old-edge edits

The exponent \(19/6\) above can be increased to \(27/8\). There is an absolute \(c>0\) such that at order \(q^3\), for the same odd fields, every \(F\)-free graph obtained by removing at most \(cq^2\) old cone labels and at most \(cq^{27/8}\) edges between the surviving old labels, then adding arbitrary edges and labels, has strictly fewer edges than the antipodally decorated \(J\)-free tangent graph. This is a retained-core result.

### An unbalanced \(F\)-free incidence bound

Let an \(F\)-free bipartite graph have parts of sizes \(x,b\), with degree at least \(d\) at each vertex on the \(b\) side. If \(d^2/x\to\infty\) and \(x/d^{3/2}\to0\), then \(b=O((x/d)^2+x/d)\). The implicit constant is absolute once the two ratio conditions hold with sufficiently strong absolute constants.

Trim the degrees on the \(b\) side to \(d\), and write \(S=\sum_{u\text{ on the }x\text{ side}}d(u)^2\). Then \(S\ge b^2d^2/x\). If \(S<2bd\), this already gives \(b<2x/d\). Otherwise the sum of pair codegrees on the \(b\) side is \((S-bd)/2\ge S/4\). For \(b\ge2\), a second application of Cauchy gives \(C_4\gg S^2/b^2\), using \(S/b^2\ge d^2/x\to\infty\) to absorb the linear term in the binomial coefficient. The claim is immediate for \(b=0,1\), since \(b>0\) requires \(x\ge d\).

For an edge \(uv\) with \(v\) on the \(b\) side, its cross link between \(N(v)\setminus\{u\}\) and \(N(u)\setminus\{v\}\) is domino-free. In Theorem M the one-sided square bound with \(o_z\le d(z)\), applied to the part of size at most \(d\), gives \(e_{\rm link}^2/d=O(d(u)^2+e_{\rm link})\). Thus \(e_{\rm link}=O(d+d(u)\sqrt d)\). Every four-cycle contributes to the links at its four edges, so
\[
 C_4=O(bd^2+\sqrt d\,S), \qquad
 S=O(b^{3/2}d+b^2\sqrt d).
\]
The second term in the bound on \(S\) can be absorbed, since \(S\ge b^2d^2/x\) and \(x/d^{3/2}\to0\). Comparing the first term with that same lower bound proves the claim.

### Quantitative excess of one new neighborhood

Suppose \(O(q^2)\) old labels are missing, let \(R\) be the deleted old edges between survivors, and put \(l(x)=d_R(x)\). For the old neighborhood \(S\) of an added vertex write \(D(S)=\sum_{x\in S} l(x)\). If \(|R|=o(q^4)\), then in an \(F\)-free extension,
\[
 |S|\le q^2+O\!\left(q^{3/2}+q^{2/3}D(S)^{1/3}\right).
 \tag{RC.1}
\]
Use the certificate count in the robust degree bound above with a trimmed neighborhood \(S'\subseteq S\) of size \(\lceil(1+\delta)q^2\rceil\). For \(\delta\ge Cq^{-1/2}\), with large absolute \(C\), the excluded \(O(q^2/\delta^2)\) roots and \(O(\sqrt q/\delta)\) choices of the full column at each good root are small fractions of their respective counts. The nonconcurrent triple bound leaves \(\Omega(\delta q^7)\) certificates with absolute constants.

Here we charge missing labels directly. For a missing label \(x\) in the full row role, at most \(O(q^4)\) certificates use it, since the four old columns come from its slice and it was a good root. In an intersection row role, put \(t_x=|N_A(x)\cap S'|\), where \(A\) is the original cone. The two per-edge certificate bounds in the robust proof give \(O(\min(qt_x^3,q^4t_x))\) certificates using \(x\) in that role, after summing over its \(t_x\) edges to the columns. For \(t_x\le4q\) this is \(O(q^4)\), so missing labels of this type lose \(O(q^6)\) certificates. For \(t_x>4q\) the bound is \(O(q^{5/2}t_x^2)\), splitting at \(t_x=q^{3/2}\). The cone variance estimate gives \(\sum_{t_x>4q}t_x^2=O(q^4)\), so this type costs \(O(q^{13/2})\) certificates even summed over every high-degree label.

Each remaining deleted edge used by a certificate meets \(S'\), so the number of relevant deleted edges is at most \(D(S)\). The two degree buckets in the robust proof lose \(O(T^2 q^3D(S)+q^7/T)\) further certificates. Take \(T\) of order \((q^4/\max(1,D(S)))^{1/3}\), which tends to infinity. Setting \(\delta\) to a sufficiently large multiple of \(q^{-1/2}+1/T\) gives more certificates than losses and establishes (RC.1).

### Applying both bounds to the exceptional sets

Repeat the \(q^{19/6}\) proof with a cap \(q^{11/8}\) on the old-edge loss \(l(x)\) at every surviving label. Moving the labels exceeding this cap, and the labels used to absorb all but \(O(cq^2)\) old-to-old additions, increases the removed label count by \(O(cq^2)\). The latter step uses the same retained-core edit bound, with loss parameter \(O(cq^4+cq^{27/8})\) when removed labels are represented as isolates. Erase the \(O(cq^2)\) residual additions during the proof and add them back in the final count. Let \(L=|R|\le cq^{27/8}\) count the deletions between the resulting survivors.

Keep the same low-loss threshold \(k=\kappa\sqrt q\) and let \(E=\{x:l(x)>k\}\). The planar slice and exact hyperplane proofs apply with the enlarged cap. The outsider losses are bounded by \(2l(z)\) in a set of \(\Omega(q^2)\) slice certificates and by \(l(z)\) in a set of \(\Omega(q^2)\) global roots, respectively. In the isotropic representative test the cap contributes \(o(q^2)\) losses in a neighborhood of order \(q^2\). All estimates on low-loss labels stay the same. The ideal-neighborhood third moment stays \(O(q^6)\), and the obstructed internal-link count becomes \(O(q^{23/12}L^{1/3})\). This is \(O(q^{35/12})=o(q^3)\) for \(L\le q^3\), and \(o(L)\) for \(L\ge q^3\).

The neighborhoods exceptional from \(B_X\) or homogeneous hyperplanes still account for only \(O(q)\) added labels. Their cross excess over \(q^2-q\) is \(o(q^3)\) by (RC.1), and they meet \(o(q^3)\) internal edges by the bipartite four-set estimate across copies of the added labels. It remains to charge the \(b\) high neighborhoods having at least \(\epsilon q^2\) neighbors in \(E\). The old side in that bipartite graph satisfies \(x=|E|=O(L/\sqrt q)=O(q^{23/8})\). Thus both ratio conditions hold with \(d=\lceil\epsilon q^2\rceil\), and the unbalanced result gives
\[
 b=O\!\left(\frac{L^2}{q^5}+\frac{L}{q^{5/2}}\right).
\]
For \(L\le q^3\) this is \(O(q)\), and the same \(o(q^3)\) edge estimate applies. For \(L>q^3\), let \(t_x\) count the exceptional neighborhoods \(S_i\) containing old \(x\). The four-set count gives \(\sum_x(t_x-3)_+^4=O(b^4)\). By Hölder,
\[
 \sum_{i=1}^b D(S_i)=\sum_x l(x)t_x
 =O\!\left(L+b(\max l)^{1/4}L^{3/4}\right)
\]
since \(\sum l=2L\) and \(\sum l^{4/3}\le(\max l)^{1/3}\sum l\). Applying (RC.1) and concavity, their total cross excess over \(b(q^2-q)\) is
\[
 O\!\left(bq^{3/2}+q^{2/3}b^{2/3}L^{1/3}
            +q^{2/3}b(\max l)^{1/12} L^{1/4}\right).
\]
Here \(b=O(L^2/q^5)\). The first two terms are \(o(L)\) up to the stated cap. The last is \(O(L^{9/4}/q^{135/32})\le Cc^{5/4}L\). Internal edges meeting these labels number \(O(q^2+bq^{3/2})\), by counting four-neighbor sets on the exceptional side through the \(O(q^2)\) added labels. This applies across the two copies even if the sets of original added labels overlap, since a complete cross rectangle cannot use a label on both sides of a loopless graph. The internal count is \(o(L)\) when \(q^3<L\le cq^{27/8}\).

Use the original edge count for the nonexceptional labels and links, keeping the explicit subtraction of \(L\) in the surviving old-edge term. Choose \(c\) small enough that \(Cc^{5/4}<1/2\), as well as small enough for the missing-label estimates. For \(L>q^3\) the subtraction absorbs the exceptional contributions and the obstructed links. For smaller \(L\) these terms cost \(o(q^3)\). The earlier margin \((1/2-O(c+c^2)+o(1))q^3\) remains positive in either case.

## Retained-cone comparison with up to order \(q^{7/2}\) old-edge edits

There is an absolute \(c>0\) such that the same strict retained-cone comparison holds with \(cq^2\) removed old labels and \(cq^{7/2}\) arbitrary old-edge deletions, with arbitrary additions. Instead of requiring exact hyperplane containment, we obtain approximate containment from the good point-line charts and charge the cross edges outside the assigned hyperplanes to old deletions.

Let \(A\) be the original old graph. Take a small fixed \(\lambda>0\), to be chosen before \(c\). Move out all old labels losing more than \(\lambda q^{3/2}\) old edges and the previous exceptional labels for old-to-old additions. The total number moved is \(O((c+c/\lambda)q^2)\). Ignore the \(O(cq^2)\) residual old-to-old additions as before. Write \(X\) for the final removed old labels, \(R\) for the surviving old deletions, \(L=|R|\), \(l(x)=d_R(x)\), and \(k_1=\lambda q^{3/2}\). Thus \(\max l\le k_1\). We can make \(|X|/q^2\) as small as needed by the choice of \(c\). Keep \(B_X=\{b:|N_A(b)\cap X|>\eta q\}\) with the previous fixed small \(\eta\).

### Almost planar slices for every large neighborhood

Let \(S\) be the old neighborhood of one new label, with \((1-\epsilon)q^2\le |S|\le(1+o(1))q^2\) and \(|S\cap B_X|\le q^2/10\), for a fixed small \(\epsilon>0\). The upper bound follows from the robust one-vertex result since \(L=o(q^4)\). Write \(S_a=S\cap N_A(a)\) and \(t_a=|S_a|\) in the full cone. By cone mixing all but \(o(q^3)\) roots are retained, have a full slice of size \(|S|/q+o(q)\), and have at least \(q/2\) full-slice labels outside \(B_X\). We may also require their actual slices to lose \(o(q)\) points to deleted root edges, using \(\sum_{u\in S}l(u)\le2L=o(q^4)\) and Markov's inequality. In the point-line chart at a surviving \(ab\) with \(b\in S_a\setminus B_X\), discard \(b\) and its unit circle from the columns, so that incidence rows cannot coincide with these columns. Discard at most \(\eta q\) whole points representing old rows in \(X\).

Count the further incidence losses across all the charts for this \(S\). A fixed broken original edge \(xy\), with \(y\in S\) and \(x\) the chart row, can act as either the broken edge to the full column \(b\) or the broken edge to a line column \(u\). The other of \(b,u\) is one of \(t_x\) old neighbors of \(x\) in \(S\). The root \(a\) is a common old neighbor of \(b,u\), giving at most \(q+1\) possibilities. If \(l_S(x)\) counts the broken edges at \(x\) with other endpoint in \(S\), the total losses are at most
\[
 O\!\left(q\sum_x l_S(x)t_x\right)
 =O\!\left(q^2 L+q^3\sqrt{k_1 L}\right)
 =O\!\left((c+\sqrt{\lambda c})q^{11/2}\right).
 \tag{AP.1}
\]
For the middle bound use \(\sum l_S\le2L\), \(\sum l_S^2\le2k_1L\), and the cone variance bound \(\sum_x(t_x-\bar t)^2=O(q^4)\), where \(\bar t=q^2|S|/|U_0|\).

Fix any small constants \(\theta,\zeta>0\). For suitably small \(c\), (AP.1) and Markov's inequality imply that, for at least \((1-\zeta-o(1))q^3\) retained roots \(a\), all but at most \(\zeta q\) of the eligible charts \(b\) lose at most \(\alpha q^{3/2}\) individual incidences, where \(\alpha>0\) can be fixed arbitrarily small before \(c\). Delete the lines losing more than \(\kappa\sqrt q\) incidences, at most \((\alpha/\kappa)q\) of them, where \(\kappa\) is the pencil lemma constant. As in that lemma's earlier application, all but at most one root \(b\) leave a linear number of columns after discarding the unit circle and these lines. Any two live intersections on one remaining line would give \(F\). Thus the pencil lemma supplies a line or circle \(D_b\) through \(b\) in the original chart for \(N_A(a)\), such that the union of \(D_b\) and the unit circle contains all but \((\alpha/\kappa)q+o(q)\) points of \(S_a\). The component pairs must intersect pairwise, since different lines and circles meet in at most two points. There are many distinct unit circles, so the pairs share a component. Two distinct other components show that the common component contains all but \(2(\alpha/\kappa)q+o(q)\) slice points. It lies in an affine plane \(P_a\) in \(B(a,-)=1\). With \(\alpha\) small, all but \(\theta q\) points of \(S_a\) thus lie in \(U_a=S_a\cap P_a\). Take \(U_a=\varnothing\) for the excluded roots. The constants \(\theta,\zeta\) may be arbitrarily small by taking \(c\) sufficiently small.

### Recovering a global hyperplane

A pair-root incidence consists of an unordered pair in \(S\) and a common old neighbor. There are at most \((q+1)\binom{|S|}{2}\) such incidences. The number for which the pair is contained in \(U_a\) at its root \(a\) is \(\sum_a\binom{|U_a|}{2}\ge(1-O(\epsilon+\theta+\zeta)-o(1))q^5/2\). In particular the number of bad incidences is \(O(\epsilon+\theta+\zeta+o(1))q^5\). For each good \(a\), count the bad incidences of other roots on pairs from \(U_a\). Summing over \(a\) counts each bad incidence at most \(q+1\) times. Hence some good \(a\) has only \(O(\epsilon+\theta+\zeta+o(1))q^3\) such bad incidences. Set \(P=P_a\), and use \(\epsilon,\theta,\zeta\) sufficiently small absolute constants. Each pair from \(U_a\) has \(q+1\) common old neighbors because the two points are not proportional. Therefore \(\Omega(q^3)\) incidences at roots \(v\) have their pair in both \(U_a\) and \(U_v\).

The case \(P_v=P\) uses at most two old roots, by the affine-line bound applied to the equations for an old label pairing to one with all of \(P\). This accounts for \(O(q^2)\) incidences. For each other \(v\) in the count, \(P_v\cap P\) is exactly the line through its pair and has at most two old points, so it accounts for just one incidence. The affine span \(H\) of \(P_v\cup P\) is a hyperplane through \(P\), and \(v\) has \(\Omega(q)\) old neighbors in \(S_H=S\cap H\). For fixed \(H\), the number of such roots is \(O(|S_H|+|S_H|^2/q)\) by the second moment of \(|N_A(v)\cap S_H|\), using pair codegree at most \(q+1\). Over the \(q+1\) hyperplanes through \(P\), the sets partition outside \(P\) and share only its \(O(q)\) old points. Consequently \(\sum_H |S_H|=O(q^2)\), and the \(\Omega(q^3)\) roots found above force \(\max_H |S_H|\ge\gamma q^2\) for an absolute \(\gamma>0\).

Choose \(\rho>0\) small and \(\theta\) smaller than a fixed fraction of \(\min(\rho,\gamma)\). If this \(H\) has also \(|S\setminus H|\ge\rho q^2\), mixing ensures that all but \(O_{\gamma,\rho}(q^2)\) roots have at least \(\gamma q/2\) and \(\rho q/2\) neighbors in the two portions, respectively. At a good such root at least three points in \(U_a\cap H\) span \(P_a\), while \(U_a\) also meets \(S\setminus H\). This is impossible. Thus \(S\) has fewer than \(\rho q^2\) points outside \(H\). Take \(\rho=O(\epsilon)\) small enough for the internal-link proofs.

### Charging points outside the assigned hyperplane

The neighborhoods failing the \(B_X\) test or assigned a homogeneous hyperplane still account for \(O(q)\) high labels, using the same four-set counts. For the other high labels \(d\), write \(H_d=\{w:B(v_d,w)=1\}\) and \(W_d=(S_d\cap H_d)\setminus B_X\). The ideal old neighborhoods \(N_0(d)=H_d\cap U_0\) have at most three representatives of each type by the same four-set argument. If \(v_d\) is isotropic, it cannot be retained. Indeed its surviving slice contains \((1-O(\epsilon+\rho))q^2\) points of \(S_d\) and \(\Omega(q^2)\) choices of \(b\) outside \(B_X\). At a chart \(v_db\), discarding the unit circle, the origin, and the at most \(\eta q\) missing whole points leaves \(\Omega(q^3)\) incidences before edge losses, since there are \(\Omega(q^2)\) lines of size \(q\) and each point lies on at most \(q+1\) lines. Broken edges at \(b\) cost \(O(qk_1)=o(q^3)\) per chart. A broken line incidence \(xu\) can affect at most \(2q\) choices of \(b\in N_A(x)\cap N_A(v_d)\), since \(x=v_d\) was excluded. Therefore the latter losses average \(O(L/q)=o(q^3)\) per chart. Some chart has \(\Omega(q^3)\) live incidences. If each line can have at most one point incident with a second live line, the total cannot exceed the number of points plus the number of lines, \(O(q^2)\). The resulting two intersections on a line give \(F\).

For a surviving \(z\in S_d\setminus H_d\), we claim that at least \(c_1 q^3\) edges of \(R\) go between \(N_A(z)\) and \(W_d\), for an absolute \(c_1>0\). Use the codegree average from the exact-containment proof to choose \(\Omega(q^2)\) retained roots \(a\in N_A(z)\) with at least \(q/2\) neighbors in \(W_d\), in the original graph. The slice of \(W_d\) belongs to the line or circle determined by \(H_d\) in the chart of \(a\). We can use \(\Omega(q)\) choices of \(b\) on that component not adjacent to \(z\) in \(A\). Indeed if \(z,v_d\) are not proportional, the hyperplanes at \(a,z,v_d\) yield a line of intersection or an empty intersection unless \(a\in\langle z,v_d\rangle\). There are only \(O(q)\) such \(a\) with \(B(a,z)=1\), and in the nonexceptional charts at most two points of the component are adjacent to \(z\). If \(z,v_d\) are proportional but distinct, their pairing-one hyperplanes are disjoint. The remaining possibility \(z=v_d\) is excluded by the preceding isotropic argument.

In the chart at \(ab\), choose \(\Omega(q)\) other component columns \(u\) outside the unit circle of \(b\), so their lines form a pencil. The line of \(z\) meets them in distinct points \(x\), omitting at most one at infinity and at most \(\eta q\) missing old labels. This gives \(\Omega(q^4)\) choices of \((a,b,u,x)\) with \(x\in N_A(b)\cap N_A(u)\cap N_A(z)\) in the original graph. If two survive at the same \(a,b\), they give \(F\) with \(a,d\) as full rows and \(b,z\) as full columns. At most \(O(q^3)\) choices can survive with no \(F\). Broken edges at \(z\) remove only \(O(q^2l(z))=o(q^4)\) choices. For \(az\) this follows by counting the \(O(q)\) column choices in each of the two roles given \(a\). For \(xz\), choose \(b\in W_d\cap N_A(x)\) in \(O(q)\) ways, then \(a\in N_A(b)\cap N_A(z)\) in \(O(q)\) ways, after which the pencil column \(u\) is determined. The bound on \(W_d\cap N_A(x)\) applies since \(x\) sees \(z\) and cannot equal \(v_d\). The four remaining old edges in a choice are \(ab,au,xb,xu\). Each such deletion is between \(N_A(z)\) and \(W_d\), and costs at most \(O(q)\) choices. For the first two roles the other column is one of \(O(q)\) neighbors of \(a\) in \(W_d\), and the intersection is then determined. For the last two roles the other column is one of \(O(q)\) neighbors of \(x\) in \(W_d\); the three old columns have at most two common old neighbors from which to choose \(a\). This proves the claim.

For an old \(y\) let \(d(y)\) count the ideal neighborhoods containing it. The third moment is \(O(q^6)\) as above. A fixed oriented deleted edge \(xy\) can contribute to at most
\[
 O\!\left(q^2+d(y)q^{3/2}\right)
\]
claims of the form \((d,z)\): count the edges from the added labels with \(y\in W_d\) to the \(q^2\) old neighbors of \(x\), using the \(K_{4,4}\)-free four-set count. Summing over deleted edges and dividing by \(c_1q^3\) bounds the number of cross edges outside the assigned hyperplanes by
\[
 O\!\left(L/q+q^{1/2}k_1^{1/3}L^{2/3}\right)
 = O\!\left(L/q+\lambda^{1/3}q L^{2/3}\right).
\]
Here \(\sum_y l(y)d(y)\le O(q^2 k_1^{1/3} L^{2/3})\) by Hölder.

### Final edge count

Apply the earlier geometric edge count to the neighborhoods after dropping their edges outside the assigned hyperplanes and add these edges back at the end. The relevant ideal neighborhoods omit only an \(O(\epsilon+\rho)\) fraction, so the same internal-link certificates apply. Obstructed links cost \(O(q k_1^{2/3} L^{1/3})=O(\lambda^{2/3}q^2 L^{1/3})\) edges by the same third-moment bound. The exceptional high vertices from \(B_X\) and the homogeneous hyperplanes contribute only \(o(q^3)\) excess as before. The low-vertex deficit absorbs its incident internal edges. The removed labels now satisfy \(|X|\le O(c+c/\lambda)q^2\), leaving a margin at least \(q^3/3\) before the additional errors when \(c\) is sufficiently small in terms of \(\lambda\).

For \(L\le q^3\), the outside edges and obstructed-link costs are \(O((\lambda^{1/3}+\lambda^{2/3})q^3)+o(q^3)\). For \(L>q^3\) they are \(O((\lambda^{1/3}+\lambda^{2/3})L)+o(L)\) and can be paid for by the explicit subtraction of \(L\) in the surviving old-edge count. Choose \(\lambda\) sufficiently small, then \(c\) small in terms of all the fixed constants. The margin over the comparator is strict in both ranges.

## Additive quotient with selected base labels

Let \(k=\mathbb F_Q\) have characteristic two, let \(H\le(k,+)\), and choose a set \(X\subseteq k\). On \(X\times(k/H)\), join distinct labels \((x,u),(y,v)\) when \(u+v=[xy]\). This is the additive quotient incidence rule used by [Kang, Wang and Zhao, Section 2](https://arxiv.org/pdf/2612.24129v1#page=4) in a different characteristic and at a different scale. Put \(h=|H|\) and \(\rho=|X|/Q\). The order is \(N=|X|Q/h\), and every vertex has \(|X|\) neighbors before loop removal. Thus at constant \(\rho\) and fixed \(h^2/Q\) its leading coefficient at the \(N^{5/3}\) scale is
\[
 \frac12\bigl(\rho h^2/Q\bigr)^{1/3}.
\]
In particular \(h^2/Q=2\) and \(\rho>4(0.536348)^3\) would suffice for the eight-vertex gap if \(J=K_{4,4}-e\) can be avoided and the resulting lower bound supplied at all large orders. One finite example exceeds this normalized coefficient, as described below.

### Exact rectangle condition

For a binary two-space \(U\subset k\), put \(I(U)=\{v:vU\subset H\}\), the intersection of the two scaled copies of \(H\) prescribed by any basis of \(U\). Say that a direction \(U\) is present in \(X\) when an affine translate of its four-point set is contained in \(X\).

If \(U,V\) are two-spaces and \(UV\subset H\), affine translates \(a+U,b+V\) in \(X\) give \(K_{4,4}\) in the full incidence relation. With arbitrary \(\tau\in k/H\), set the row heights to \([xb]+\tau\) and the column heights to \([a(y-b)]+\tau\). The cross test reduces to \((x-a)(y-b)\in H\). When a base \(z\) occurs on both sides, the height difference there is \([z^2+(z-a)(z-b)]=[z^2]\). Thus the eight vertices are distinct whenever the two translates are disjoint or their intersection avoids \(D=\{z:z^2\in H\}\).

Conversely in a \(J\)-copy all four base coordinates on either side are distinct, since distinct heights over the same base have no common neighbors. Anchor at a full row and full column \(a,b\). The differences from the other two full rows span a two-space \(U\), and those from the other two full columns span a two-space \(V\), with \(UV\subset H\). The fourth row difference belongs to \(I(V)\), and the fourth column difference belongs to \(I(U)\). If every intersection \(H\cap tH\) for \(t\notin\{0,1\}\) has dimension at most two, then these two orthogonal spaces are exactly \(U,V\). Therefore the fourth row and column complete the two affine planes, the last incidence is present, and all \(J\)-copies are \(K_{4,4}\) copies. In this case the preceding direction and distinct-label criterion characterizes avoidance exactly. The eligible directions are paired by the involution \(U\mapsto I(U)\) where \(\dim I(U)=2\).

For \(X=k\) and \(h^2/Q\) bounded above one by a positive constant, some nonidentity ratio has overlap of dimension at least two: the \((h-1)(h-2)\) ordered ratios of distinct nonzero elements of \(H\) cannot fit injectively into the \(Q-2\) possible ratios. Taking disjoint translates of the associated two-spaces gives \(K_{4,4}\). Thus retaining every base label cannot increase the coefficient by this route.

### Two obstructions to selecting a dense base set

First, suppose \(h=o(Q)\), \(|X|\ge(1/2+\epsilon)Q\) for fixed \(\epsilon>0\), and some \(H\cap tH\) with \(t\notin\{0,1\}\) has dimension at least three. Then the graph contains \(K_{4,4}\) for sufficiently large \(Q\). Work in \(X\setminus D\), whose density still exceeds \(1/2\). There is a present direction \(V=a\langle 1,t\rangle\) in that set. For this, choose arbitrarily many vectors \(a_i\) with the pairs \((a_i,ta_i)\) collectively independent over \(\mathbb F_2\), by picking \(a_i,ta_i,(1+t)a_i\) outside the previously spanned space. The excluded choices are the union of three spaces of bounded size when the required number of pairs is fixed and \(Q\) grows. Identify an affine coset of their span with a four-letter grid, in which coordinate \(i\) is a choice in \(\langle a_i,ta_i\rangle\). One such coset has at least the global density of \(X\setminus D\). By the [density Hales–Jewett theorem](https://annals.math.princeton.edu/2012/175-3/p06), there is a combinatorial line. The sum of the \(a_i\) over its nonempty variable positions gives the required nonzero \(a\). Now \(I(V)\) has dimension at least three. A coset of any three-space in it contains at least five points of \(X\setminus D\). Two of the ten unordered pair differences of five points coincide, since there are only seven nonzero differences in that space. Their four distinct endpoints give a present two-space \(U\subset I(V)\). Both translates avoid \(D\), completing the witness.

In particular at the target compression \(Q=2^{2j+1}\), \(h=2^{j+1}\), any candidate with base density bounded above \(1/2\) must have \(\dim(H\cap tH)\le2\) for every nonidentity ratio. Equivalently \(H^\perp\), under the absolute trace pairing, has intersections of dimension at most one with its distinct scalar multiples:
\[
 \dim(H\cap tH)=1+\dim(H^\perp\cap t^{-1}H^\perp).
\]
This is the usual binary Sidon-space condition on the trace dual. The even-ambient result of [Davis](https://itsdavis.com/solved-conjectures/results/binary-sidon-spaces/) concerns dimension \(j\) in ambient dimension \(2j\), whereas the condition here concerns ambient dimension \(2j+1\). It does not exclude these candidates.

Second, even when all those intersections have dimension at most two, a base set containing an affine subspace of bounded codimension cannot work if any eligible \(U,V\) exist. Write \(W\) for the direction of the large affine subspace. The sets of \(s\) for which \(sU\subset W\) and of \(s^{-1}\) for which \(s^{-1}V\subset W\) are additive subspaces of codimension at most twice that of \(W\), in their respective variables. There are \(c_W Q+O(\sqrt Q)\) nonzero \(s\) meeting both tests, with \(c_W\) the product of the two subspace densities and bounded below by a positive constant. To prove this, expand the two subspace indicators by their annihilator characters. All character coefficients are nonnegative and sum to one for each indicator. The trivial term is the stated main term, and the Kloosterman bound controls every nontrivial term by \(O(\sqrt Q)\). For such an \(s\) the product condition is unchanged and both two-spaces admit disjoint translates in the affine subspace, since their sum has size at most sixteen. This excludes, in particular, simple lifts of a finite base mask depending on only a bounded number of binary linear coordinates.

### A finite high-density example

In \(\mathbb F_{32}\) with modulus \(T^5+T^2+1\), write field elements as coefficient bit masks and take
\[
 H=\{0,1,2,3,4,5,6,7\},\quad
 X=\{0,1,2,3,4,5,6,9,10,11,12,14,15,16,19,21,22,25,26,28,31\}.
\]
The graph has 84 vertices and 870 edges, giving \(870/84^{5/3}=0.5399917\ldots\). The [exhaustive graph verifier](scripts/check_additive_base_mask.py) checks the eight-vertex avoidance directly. The mask was found by imposing constraints from the product-rectangle criterion. At \(Q=128\) an exploratory search with a bounded solver budget and target 80 base labels returned some unsatisfiability results and several unresolved runs, with no construction from that run. No generalization of the finite mask or all-order lower bound has been established.


### No full-height base mask of density above one half at increased compression

In fact fix \(\epsilon>0\). For sufficiently large \(Q\), if \(h=o(Q)\), \(h^2/Q>1\) and \(|X|\ge(1/2+\epsilon)Q\), the graph contains \(K_{4,4}\). Since \(h,Q\) are powers of two, the strict compression condition gives \(h^2/Q\ge2\). The result applies to arbitrary nonlinear base masks. In particular it excludes an infinite family in the full-height scheme with \(h^2/Q=2\) that could transfer the finite example above.

The contact-dimension argument already covers every \(H\) with \(\dim(H\cap tH)\ge3\) for some \(t\notin\{0,1\}\). Hence assume all these intersections have dimension at most two. Ratio counting then gives \(\Omega(Q)\) ratios of intersection dimension two, since their nonzero counts are at most one otherwise and the sum is \((h-1)(h-2)\ge(2-o(1))Q\). Consequently there are \(\Omega(Q^2)\) eligible two-spaces \(U\) with \(\dim I(U)=2\): use \(\langle a,ta\rangle\) for each such ratio and nonzero scale, with at most six representations per direction. Write \(V=I(U)\); then \(I(V)=U\). This is a scalar-equivariant involution, with \(I(sU)=s^{-1}V\).

For any binary subspace \(W\) of bounded codimension \(k_0\) in \(k\), there are at least \(cQ^2 2^{-4k_0}\) eligible \(U\) with both \(U\) and \(I(U)\) contained in \(W\), for all sufficiently large \(Q\). Indeed for any eligible pair the two conditions \(sU\subset W\) and \(s^{-1}V\subset W\) are membership tests in subspaces of codimension at most \(2k_0\). The earlier Kloosterman estimate gives at least \(Q2^{-4k_0}/2\) such scales. Summing over eligible \(U\) counts each target direction at most \(Q-1\) times.

It remains to choose \(W\) so that almost every two-space in it is present in one dense coset of \(X\setminus D\). The Fourier argument below gives the exceptional count at the scale required by the Kloosterman bound. Write \(f=1_{X\setminus D}\), of mean at least \(1/2+\epsilon/2\) for large \(Q\). For a nested sequence \(W_i\) of binary subspaces starting at \(W_0=k\), write \(f_i\) for conditional expectation on the cosets of \(W_i\). Given \(W_i\) of codimension \(k_i\), refine to \(W_{i+1}\) so that the global Fourier coefficients of \(f-f_{i+1}\) are all at most \(\delta_i=\gamma 2^{-3k_i}\) in magnitude. It suffices to intersect with the kernels of all characters with \(|\widehat f|>\delta_i\), at most \(\delta_i^{-2}\) characters by Parseval. Here \(\gamma>0\) is a sufficiently small constant depending on \(\epsilon\). In at most \(1+\lceil1/\eta\rceil\) steps there is an \(i\) with \(\|f_{i+1}-f_i\|_2^2\le\eta\), since the energies increase by these squared differences and are at most one. Choose \(\eta>0\) small depending on \(\epsilon\), then \(\gamma\) small as needed. All codimensions remain bounded independently of \(Q\).

Put \(W=W_i\). A positive \(\epsilon\)-dependent fraction of its cosets have mean \(p\ge1/2+\epsilon/4\). Choose one such coset \(C\) on which the average absolute difference \(|f_{i+1}-f_i|\) is at most \(O_\epsilon(\sqrt\eta)\), by averaging the squared difference. On \(C\), replace \(f\) temporarily by \(g=p+(f-f_{i+1})|_C\), with values in \([-1,2]\). It has mean \(p\). On the additive group of \(W\), after translating \(C\) to \(W\), every nonconstant Fourier coefficient of \(g\) has magnitude at most \(2^{k_i}\delta_i=\gamma 2^{-2k_i}\). This follows by expressing the coefficient on the coset as a sum of at most \(2^{k_i}\) coefficients on \(k\). For products of two or three shifted factors averaged over \(C\), replacing \(f\) by \(g\) costs \(O_\epsilon(\sqrt\eta)\) uniformly in the shifts. Indeed telescope the product, use boundedness, and note that shifts in \(W\) preserve \(C\).

For uniform \(a,b\in W\), let the two-factor and three-factor correlations of \(g\) be
\[
 P_g(a)=\mathbb E_{x\in C}g(x)g(x+a),\qquad
 T_g(a,b)=\mathbb E_{x\in C}g(x)g(x+a)g(x+b).
\]
Their means are \(p^2,p^3\), respectively. If \(\omega\) is the largest nonconstant Fourier magnitude, their variances are \(O(\omega^2)\). For pairs use \(\widehat g(\xi)^2\). For triples use \(\widehat g(\xi)\widehat g(\zeta)\widehat g(\xi+\zeta)\), use the small bound on one nonconstant factor in each nonconstant term, and sum the squares of the other two by Parseval. Applying the same bounds to the pair and triple shifts within \(\{0,a,b,a+b\}\) loses only a fixed factor in the exceptional fraction.

If \(U=\langle a,b\rangle\) has dimension two and is absent from \(X\setminus D\) in \(C\), the number \(s_x\) of selected points among \(x,x+a,x+b,x+a+b\) is at most three. Thus \(3\binom{s_x}{3}\le\binom{s_x}{2}\). Averaging yields \(12p^3\le6p^2+o_\epsilon(1)\) whenever all of the pair and triple correlations are sufficiently close to their stated means. More precisely this comparison tolerates a fixed error depending only on \(\epsilon\), since \(12p^3-6p^2\) is bounded below away from zero. First choose \(\eta\) so the uniform replacement error is below this tolerance. Chebyshev then bounds the exceptional fraction of independent ordered pairs by \(O_\epsilon(\omega^2)\). Thus the number of absent \(U\) in \(W\) is at most \(O_\epsilon(\gamma^2 2^{-4k_i}|W|^2)\). Taking \(\gamma\) small makes this less than half the number of eligible paired directions wholly in \(W\). Since \(I\) is an involution, some eligible pair has neither direction absent. The two translates in \(X\setminus D\) give \(K_{4,4}\) by the rectangle test.


### Compression four and masks on the height coordinate

Let \(\rho_*\in(0,1)\) be the root of \(1-8p+28p^2-42p^3=0\), approximately \(0.2943688\). In the same characteristic-two incidence graph with all heights, if \(h^2/Q\ge4\), \(h=o(Q)\), and \(|X|\ge(\rho_*+\epsilon)Q\), then the graph contains \(K_{4,4}\) for sufficiently large \(Q\). In particular the full-height model with compression \(h^2/Q=4\) can have at most \(0.527984\) as its limiting upper edge coefficient. This is below the present matching-deletion upper coefficient, and the statement leaves higher compression at smaller base densities open.

To prove this, remove \(D\) from the base set as before. We may assume all the spaces \(I(U)\) have dimension at most a fixed \(M=M(\epsilon)\). In fact, if a ratio \(t\) has \(\dim(H\cap tH)>M\), first find a present direction \(a\langle1,t\rangle\) by density Hales–Jewett. Then \(I(a\langle1,t\rangle)\) has a coset with positive fixed density in \(X\setminus D\). For large enough \(M\) that coset contains a four-point affine plane, by counting unordered pair differences. This gives the witness. Now \(\Omega_\epsilon(Q)\) ratios \(t\notin\{0,1\}\) have \(\dim(H\cap tH)\ge3\). Indeed their nonzero intersection sizes are bounded by \(2^M-1\), are at most three for the ratios of dimension less than three, and sum to \((h-1)(h-2)\ge(4-o(1))Q\).

Apply the Fourier regularity decomposition above with a smaller tolerance, so the selected coset \(C\) of a bounded-codimension space \(W\) has \(p\ge\rho_*+\epsilon/2\). The largest nonconstant coset Fourier coefficient of \(g\) can be made at most \(\gamma 2^{-B k_0}\), where \(k_0=\operatorname{codim}(W)\), \(\gamma\) is a small constant, and \(B\) is an arbitrarily large fixed constant depending on \(\epsilon\). This just changes the refinement thresholds in the same energy argument.

There are at least \(c_\epsilon Q^2 2^{-B_0 k_0}\) present directions \(U\) in \(C\) with \(I(U)\subseteq W\) and \(\dim I(U)\ge3\), for fixed \(B_0=B_0(\epsilon)\). Here is a scale count proving this stronger use of Hales–Jewett. For each of the \(\Omega_\epsilon(Q)\) ratios \(t\) above, choose \(\ell\) independent pairs \(a_i,ta_i\), where \(\ell\) is the length required by density Hales–Jewett at a fixed lower bound on the density. Let \(T\) be their \(2\ell\)-dimensional span. Each nonempty wildcard set \(J'\subseteq\{1,\ldots,\ell\}\) gives the possible direction
\[
 U_{J'}=\langle a_{J'}, t a_{J'}\rangle,\qquad
 a_{J'}=\sum_{i\in J'} a_i .
\]
Let \(Z\) be the span of the spaces \(I(U_{J'})\), of dimension at most \((2^\ell-1)M\). By the same reciprocal scale count, at least \(Q2^{-k_0(2\ell+(2^\ell-1)M)}/2\) scales satisfy \(sT\subseteq W,\ s^{-1}Z\subseteq W\) for large \(Q\). For each such scale a coset of \(sT\) inside \(C\) has at least the mean density of \(X\setminus D\) in \(C\). A combinatorial line yields a present \(U=sU_{J'}\) with \(I(U)\subseteq W\). For a fixed \(t,U,J'\) at most three scales can yield \(U\), and each \(U\) has at most six possible ratios \(t\). This proves the count.

For a three-dimensional space \(L\subseteq W\) suppose every two-space in \(L\) has the typical pair and triple correlations from the preceding argument. If \(X\setminus D\) has no affine two-plane in any relevant translate of \(L\) inside \(C\), the occupancy \(s_x=|(x+L)\cap(X\setminus D)|\) is at most four. Counting unordered pair differences proves this cap in dimension three. The polynomial
\[
 1-s+\binom{s}{2}-\tfrac34\binom{s}{3}
\]
is nonnegative at every integer \(0\le s\le4\). The expected three binomial moments for a typical \(L\) are within the fixed tolerance of \(8p,28p^2,56p^3\), because each tested triple lies in a two-space and tested pairs and triples are appropriately shifted. This contradicts \(1-8p+28p^2-42p^3<0\) when the tolerance is small enough. The cubic is strictly decreasing, so there is a uniform margin for \(p\ge\rho_*+\epsilon/2\).

A nontypical two-space \(V'\) can spoil \(I(U)\) for only boundedly many \(U\), since \(V'\subseteq I(U)\) implies \(U\subseteq I(V')\) and the latter has dimension at most \(M\). The number of nontypical two-spaces is \(O_\epsilon(\gamma^2 2^{-2Bk_0}|W|^2)\). Taking \(B>B_0\) and \(\gamma\) sufficiently small therefore leaves a present \(U\) counted above with every two-space in \(I(U)\) typical. A three-space in \(I(U)\) then supplies a present \(V\), giving \(K_{4,4}\). For compression four the coefficient bound follows by substituting \(\rho_*\) in \(\tfrac12(4\rho)^{1/3}\).

There is a separate obstruction if all base labels are kept but the same height set \(Y\subseteq k/H\) is used at each base. Assume that \(|Y|/|k/H|\) is bounded below by a positive constant and \(|k/H|\to\infty\). If an eligible pair \(U,V\) with \(UV\subset H\) exists, then for sufficiently large height order this masked graph still contains \(K_{4,4}\). Fix a basis \(u_1,u_2\) of \(U\), and define \(\psi_i(b)=[u_i b]\). Both maps and their sum are surjective linear maps to the height space. Greedily choose \(\ell\) vectors \(b_i\) with the pairs \((\psi_1(b_i),\psi_2(b_i))\) collectively independent in the height space, even modulo the bounded space \(\psi_1(U)\). At each step avoid the preimages of the span already obtained under each of the three surjective maps. A coset of the resulting \(2\ell\)-space has at least the density of \(Y\). A combinatorial line gives four heights
\[
 \tau,\ \tau+\psi_1(b),\ \tau+\psi_2(b),\ \tau+\psi_1(b)+\psi_2(b)
\]
in \(Y\), with \(b\) the sum of a nonempty subset of the chosen \(b_i\). By independence modulo \(\psi_1(U)\), one has \(b\notin U+V\), since \(\psi_1(V)=0\). Take the four row bases in \(U\) at the heights \(\tau+[xb]\) and the four column bases in \(b+V\) at height \(\tau\). This gives all sixteen incidences with disjoint base sets. Thus common height masks alone cannot preserve an increased leading coefficient in the additive quotient. This does not cover height subsets depending on the base label.


### Full-height masks cannot improve the coefficient at any fixed compression

Fix an integer \(\nu\ge1\) and \(\epsilon>0\). If \(h^2/Q=2^\nu\) and \(|X|/Q\ge 2^{-\nu}+\epsilon\), then the characteristic-two additive quotient with all heights on \(X\) contains \(K_{4,4}\) for sufficiently large \(Q\). Consequently for every fixed compression, the full-height model has limiting upper coefficient at most \(1/2\). The case \(h^2/Q\le1\) follows just by counting edges in the original relation. The proof replaces the linear Fourier step by quadratic regularity. It concerns fixed compression and arbitrary selection of bases, not arbitrary individual height choices.

As before remove \(D\) from \(X\), and assume that all \(I(U)\) have bounded dimension \(M=M(\nu,\epsilon)\), using density Hales–Jewett in any offending ratio and the elementary bound on parallelogram-free sets in a large affine subspace. Ratio counting now gives \(\Omega_{\nu,\epsilon}(Q)\) ratios with intersection dimension at least \(\nu+1\). All other ratios contribute at most \(2^\nu-1\) nonzero elements apiece and the total is \((h-1)(h-2)=(2^\nu+o(1))Q\). The same reciprocal-scale argument used for compression four has the following general consequence. In any affine coset \(C\) of a subspace \(W\) of bounded codimension \(k_0\) in which \(X\setminus D\) has density at least a fixed positive constant, there are at least
\[
 c Q^2 2^{-B_0 k_0}
\]
present two-spaces \(U\) in \(C\) with \(I(U)\subseteq W\) and \(\dim I(U)\ge\nu+1\). The constants \(c,B_0\) depend only on \(\nu,\epsilon\) and the density lower bound. To obtain it use the independent-pair grid for each of the ratios, and place the scaled grid in \(W\) and the reciprocal-scaled span of all wildcard orthogonal spaces in \(W\). The multiplicities are bounded exactly as in the compression-four argument. Any specified two-space \(V\) can be a subspace of \(I(U)\) for only a bounded number of \(U\), because then \(U\subset I(V)\).

**Quadratic decomposition on a dense coset.** We give the details of the regularity needed here to specify its dependence on codimension. Use the [Tao–Ziegler inverse theorem for \(U^3\) in low characteristic](https://arxiv.org/abs/1101.1469). A nonclassical quadratic phase over \(\mathbb F_2\) is measurable with respect to a linear form and a classical quadratic form. Indeed its degree-two normal form is a constant plus a sum of linear bits divided by four and a classical quadratic divided by two. Subtracting the parity of the first sum divided by four leaves a classical quadratic phase, since for a sum of bits the difference between the sum and its parity, divided by two, equals the number of pairs of ones modulo two.

Starting with a factor generated by finitely many linear and classical quadratic forms, we can refine it so the conditional expectation of \(f=1_{X\setminus D}\) leaves a residual of arbitrarily small \(U^3\) norm. Each inverse step adjoins the linear and quadratic data of the detected phase and increases the conditional-expectation energy by a fixed amount until the threshold is attained. We can also refine any such factor so the quadratic forms have high joint polar rank on the common kernel of its linear forms. If a nonzero quadratic combination has polar rank below a prescribed threshold on that kernel, its global rank is at most that threshold plus twice the linear codimension. A binary quadratic of polar rank \(R\) is a function of at most \(R+1\) linear coordinates: quotient by the polar radical, and include one linear coordinate for the restriction to the radical. Replace a contributing quadratic by these linear coordinates, retaining the other quadratics. This refines the factor while reducing the number of quadratics. Repeat with the rank threshold reevaluated at the current codimension and number of forms. The complexity remains bounded for any fixed growth function.

Use a bounded chain of coarse factors regularized for high rank. Between consecutive coarse factors first refine to an intermediate fine factor making \(f-f_{\rm fine}\) uniformly small in \(U^3\), to a tolerance prescribed by the current coarse complexity. Then regularize the intermediate factor to obtain the next coarse factor. By the energy bound there is a coarse-to-fine step with \(\|f_{\rm fine}-f_{\rm coarse}\|_2^2\) below any given constant, since the fine energy lies between the two coarse energies. On a coset \(C\) of the selected coarse linear kernel \(W\), choose a mean \(p\ge 2^{-\nu}+\epsilon/2\) and small average \(|f_{\rm fine}-f_{\rm coarse}|\) there. Such a coset exists by the same density and energy averaging used for the linear decomposition. On \(C\) write \(f=f_{\rm str}+f_{\rm sml}+f_{\rm unif}\). The first term is \(F(\mathbf Q(x))\) for a bounded \([0,1]\)-valued function \(F\) and the vector \(\mathbf Q\) of its high-rank quadratics on the coset. The second term has arbitrarily small constant \(L^1\) norm there, and the third has as small a \(U^3(W)\) norm as required in terms of the coarse codimension and number of quadratics. For the last statement, restriction to a coset raises the \(U^3\) norm by at most \(2^{k_0/2}\): multiply by the coset indicator, expand it as a linear character sum of coefficient mass one, and observe that all cube vertices belong to the coset precisely when their start belongs and all three increments lie in \(W\).

**Plane counts from the structured factor.** Translate \(C\) to \(W\), and let \(\mathbf B\) be the vector of polar forms of \(\mathbf Q\). For almost all ordered independent pairs \(a,b\in W\), the set of linear forms \(B_i(a,-),B_i(b,-)\) is linearly independent. For each possible nontrivial relation, conditioning on one of \(a,b\) bounds its probability by \(2^{-R}\) when every nonzero polar combination has rank at least \(R\) on \(W\). For a pair passing this test, \((\mathbf Q(x),\mathbf Q(x+a)-\mathbf Q(x),\mathbf Q(x+b)-\mathbf Q(x))\) is nearly uniform in its three blocks when \(x\) is uniform in \(C\). A nonzero test character on the first block gives a quadratic sum of magnitude at most \(2^{-R/2}\), irrespective of its linear term. A test supported only on the other two blocks is a nonzero linear character unless trivial. Fourier inversion gives total variation at most \(2^{3m}2^{-R/2}\) for \(m\) quadratics. In particular the uniform mean \(p_F\) of \(F\) differs from \(p\) by as little as desired. The structured four-point plane average for the pair \(a,b\) differs by a small error from
\[
 D_{\mathbf B(a,b)},\qquad
 D_z=\mathbb E_{\alpha,\beta,\gamma}
 F(\alpha)F(\beta)F(\gamma)F(\alpha+\beta+\gamma+z),
\]
where \(\alpha,\beta,\gamma\) are uniform in \(\mathbb F_2^m\).

For all but an arbitrarily small prescribed fraction of ordered pairs \(a,b\), the actual \(f\)-plane average has the same approximation, with an error bounded by a small constant depending only on \(\nu,\epsilon\). To remove \(f_{\rm sml}\), telescope the product and use its \(L^1\) norm, uniformly in shifts on \(C\). The remaining product terms using \(f_{\rm unif}\) have small mean square over \((a,b)\). After squaring a term and putting the difference of the two starting points equal to a third increment, each is a \(U^3\) cube inner product. The Gowers–Cauchy–Schwarz inequality bounds it by the product of the eight \(U^3\) norms, including two small factors. All other functions are bounded by two. Chebyshev and the above rank tests now give an exceptional fraction smaller than any specified function of the coarse complexity, by the chosen uniformity and rank thresholds. Mark a two-space bad if any ordered basis fails these tests, costing at most a factor of six.

**Getting a present perpendicular direction.** Take a present \(U\) from the reciprocal-scale count such that every two-space of \(L=I(U)\) passes the plane tests. Such \(U\) exists, since each bad two-space spoils only boundedly many eligible \(U\), and the exceptional fraction was chosen small relative to \(2^{-B_0 k_0}\). We have \(d=\dim L\ge\nu+1\). Fix \(a\ne0\) in \(L\) and consider the linear map \(b\mapsto\mathbf B(a,b)\) on \(L\), whose kernel contains \(a\). If its kernel has dimension at least two, take \(b\) independent of \(a\) in the kernel. Then \(D_0\ge p_F^4\) by additive Fourier expansion. Otherwise its image \(S'\) has size \(2^{d-1}\ge2^\nu\). Averaging \(D_z\) over \(z\in S'\) is the four-term additive energy of the mean of \(F\) on the quotient by \(S'\), so is at least \(p_F^4\). Also \(D_0\le p_F^3\) by \(0\le F\le1\). Some nonzero \(z\in S'\) therefore has
\[
 D_z\ \ge\ p_F^4-p_F^3/|S'|,
\]
which is positive by a fixed margin since \(p_F>2^{-\nu}\) by a fixed margin. Select \(b\in L\) mapping to \(z\), so \(b\) is independent of \(a\). In both cases the plane average for \(\langle a,b\rangle\) is positive, provided the small constant errors in the plane tests were chosen below this margin. This gives a present perpendicular direction \(V\subseteq I(U)\) in \(C\). The product rectangle test yields \(K_{4,4}\), proving the assertion.
