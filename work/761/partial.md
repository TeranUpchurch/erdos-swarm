# Erdős Problem 761: partial result

Notation: δ(G) is the maximum, over orientations D of G, of the least number of classes in a
partition of V(G) into sets inducing acyclic subdigraphs. All graphs are finite. δ is monotone
under subgraphs, and δ(G) ≤ χ(G). The question is whether χ → ∞ forces δ → ∞. (The problem's second
question is equivalent to this one; see prior_art.md.)

**What is proved.** The answer is yes, with explicit bounds, for two families that can have large χ
and *fractional* chromatic number close to 2, where the Mohar–Wu fractional theorem gives nothing.

* **Theorem A (Schrijver graphs).** Let SG(n,k) be the Schrijver graph, with n ≥ 2k and
  χ = n−2k+2.
  1. For every 0<ε<1 there is T(ε) such that for all k ≥ 2 and all n with n−2k ≥ T(ε),
     δ(SG(n,k)) ≥ (1−ε) χ(SG(n,k)).
  2. If 2 ≤ n−2k ≤ √k/8, then δ(SG(n,k)) ≥ χ(SG(n,k)) − 2.

  Since SG(n,k) ⊂ KG(n,k) and both have the same χ, the same bounds hold for Kneser graphs. So
  δ(KG(n,k)) = (1−o(1)) χ(KG(n,k)) as n−2k → ∞, uniformly in k ≥ 2. (The earlier bound recorded in
  prior_art.md is χ/16 for Kneser graphs. For k=1 the graph is K_n and δ(K_n)=O(n/log n), so k ≥ 2
  is needed.)

* **Theorem B (iterated generalized Mycielskians).** Let r_1,…,r_t ≥ 2.
  1. For **every** graph K with χ(K) > q^{q+1}, and every t ≥ (q+1)(2⌈log2(q+1)⌉+4),
     δ(M_{r_t}(…M_{r_1}(K)…)) > q (q ≥ 1).
  2. For t ≥ 2, δ(M_{r_t}(…M_{r_1}(K_2)…)) ≥ ⌊t/2⌋ − 2⌈log2 t⌉ − 2. Here χ = t+2.

**What remains.** The full problem. The method needs large "overlapping bicliques" in G (Lemma 2).
It says nothing about graphs without them, for instance C_4-free graphs, and nothing about an
arbitrary graph of large chromatic number. Even "χ ≥ C implies δ ≥ 3" stays open.

Novelty has been judged only against prior_art.md (no network access here). The random orientation
of bicliques is standard. What appears new is its use with overlapping families, and the two theorems.

---

## 1. Tools

**Lemma 1.** A uniformly random orientation of K_{m,m} is acyclic with probability at most
(2m)!·2^{−m²}.

*Proof.* Every acyclic orientation is induced by a linear order of the 2m vertices, so there are at
most (2m)! of them among 2^{m²}. ∎

**Lemma 2 (transfer).** Let G, H be graphs and (F_x)_{x∈V(H)} subsets of V(G), such that for
xy ∈ E(H) every vertex of F_x is adjacent in G to every vertex of F_y. (The sets of non-adjacent x
may overlap arbitrarily.) Let q, m ≥ 1 with |F_x| > q(m−1) for all x. Suppose D is an orientation of
G such that

(*) for all xy∈E(H) and all m-sets X⊂F_x, Y⊂F_y, the arcs of D between X and Y contain a directed
cycle.

If χ(H) > q, then δ(G) > q.

*Proof.* Let V(G)=V_1∪…∪V_q be any partition. For each x choose i(x) with |F_x∩V_{i(x)}| ≥ m, which
exists by pigeonhole. As χ(H)>q, some edge xy has i(x)=i(y)=i. By (*) D[V_i] contains a directed
cycle. So D has no partition into q acyclic sets. ∎

**Lemma 3 (counting).** Consider at most E ≥ 1 pairs (P,Q) of disjoint sets of size at most N, all
P–Q pairs being edges of a graph. Suppose that for each such (P,Q) the P–Q edges are oriented by
independent fair bits (different pairs (P,Q) may be dependent). If
m ≥ 2log2(2N) + √(log2 E) + 1, then with positive probability, for every (P,Q) and all m-sets X⊂P,
Y⊂Q, there is a directed cycle between X and Y.

*Proof.* By Lemma 1 the expected number of failures is at most
E·C(N,m)²(2m)!·2^{−m²} ≤ E·N^{2m}·C(2m,m)·2^{−m²} ≤ E(2N)^{2m}2^{−m²}. This is < 1 because, with
s=√(log2 E), m(m−2log2(2N)) ≥ (s+1)² > log2 E. ∎

---

## 2. Proof of Theorem A

SG(n,k) has as vertices the k-subsets of the cycle Z_n containing no two cyclically consecutive
elements ("stable sets"), with disjoint sets adjacent. Schrijver's theorem (Nieuw Arch. Wiskd. 26
(1978) 454–461) says χ(SG(n,k)) = n−2k+2 for n ≥ 2k, k ≥ 1.

Put t=n−2k, and let c ≥ 1 with 2c ≤ t. Let G=SG(n,k) and H=SG(n,k+c); this makes sense as
n ≥ 2(k+c). For x∈V(H) let F_x be the set of all k-subsets of x. Subsets of stable sets are stable,
so F_x⊂V(G) and |F_x| = N := C(k+c,k). If x∩y=∅, every member of F_x is disjoint from every member of
F_y. So the hypothesis of Lemma 2 on G, H, F holds.

Take q = t−2c+1. Then χ(H) = n−2(k+c)+2 = t−2c+2 > q. Orient G uniformly at random and apply Lemma 3
to the pairs (F_x,F_y), xy∈E(H). There are at most 4^n of them, so log2 E ≤ 2n. We get:

> (1) If N > q(m−1), where N=C(k+c,k), q=t−2c+1 and m=⌈2log2(2N)+√(2n)+1⌉, then
> δ(SG(n,k)) ≥ t−2c+2.

**Part 2.** Let 2 ≤ t ≤ √k/8 and c=1. Then N=k+1, q=t−1, n=2k+t ≤ 2k+√k/8, and
m−1 < 2log2(2k+2)+√(2n)+1. For all k ≥ 1 we have 2log2(2k+2)+1 ≤ 5√k. (There is equality at k=1.
Write g(k)=2log2(2k+2)+1; g/√k is decreasing because g'(k) < 2.89/(k+1) < g(k)/(2k), using
g(k) ≥ 5 for k ≤ 6 and g(k) ≥ 9 for k ≥ 7.) Also √(2n) ≤ √(4.25k) < 2.1√k. Hence
q(m−1) < (√k/8)(7.1√k) < k < N, and (1) gives δ ≥ t = χ−2. ∎

**Part 1.** Let 0<ε<1, k ≥ 2, t ≥ 4/ε, and c=⌊εt/2⌋, so c ≥ 2 and 2c ≤ t. Then
t−2c+2 ≥ (1−ε)t+2 ≥ (1−ε)(t+2) = (1−ε)χ, so it remains to verify the hypothesis of (1) for t ≥ T(ε).

Put M=k+c. As min(k,c) ≥ 2, N=C(M,c) ≥ C(M,2) ≥ M²/4. Also t < (2/ε)(c+1) ≤ 3c/ε ≤ 3M/ε, so
q ≤ t ≤ 3M/ε and n=2k+t ≤ 5M/ε. Thus m−1 ≤ 2log2(2N)+b with b=√(10M/ε)+1. The function
u ↦ u/(2log2(2u)+b) is increasing for u ≥ 2, since there 2log2(2u)+b > 2/ln 2. So

N/(q(m−1)) ≥ (ε/(3M))·(M²/4)/(2log2(M²/2)+b) = εM / (12(2log2(M²/2)+√(10M/ε)+1)).

The right side tends to infinity with M for fixed ε, so it exceeds 1 for M ≥ M_0(ε). Since
M ≥ c ≥ εt/2−1, this holds for all k ≥ 2 once t ≥ T(ε). ∎

*Remark.* χ_f(SG(n,k)) ≤ χ_f(KG(n,k)) = n/k = 2+t/k → 2 when k/t → ∞, so for such parameters the
result does not follow from bounds in terms of χ_f.

---

## 3. Proof of Theorem B

**Definition.** For r ≥ 2, M_r(G) has vertex set V(G)×{0,…,r−1} ∪ {w}. Its edges are (u,0)(v,0) and
(u,i)(v,i+1) for 0≤i≤r−2, for every ordered pair (u,v) with uv∈E(G), together with (u,r−1)w for all
u∈V(G). M_2 is the usual Mycielskian.

**The graph K∗m.** For a graph K and m ≥ 1 let K∗m have vertices (y,B), y∈V(K), B⊂[m], with
(y,B)~(y',B') iff yy'∈E(K) and B∩B'=∅.

**Lemma 4.** M_{r_m}(…M_{r_1}(K)…) contains K∗m as a subgraph if all r_i ≥ 2.

*Proof.* In M_r(G), for i,j∈{0,1}, (u,i)~(v,j) iff uv∈E(G) and not i=j=1. By induction, the vertices
(…((y,i_1),i_2)…,i_m) with all i_j∈{0,1} induce K∗m, with B={j: i_j=1}. ∎

**Lemma 5.** Let K be a graph and let m, a, q ≥ 1 with m ≥ 2a. Let
s=⌈2(a+1)+√(2a log2 m)+1⌉. If 2^a > q(s−1) and χ(K×KG(m,a)) > q, then δ(K∗m) > q. (Here × is the
categorical product.)

*Proof.* Let H=K×KG(m,a) and, for a vertex (y,A) of H, F_{(y,A)}={(y,B): B⊂A}, of size 2^a. If
(y,A)~(y',A') then yy'∈E(K) and A∩A'=∅, so all B⊂A, B'⊂A' are disjoint and F_{(y,A)}, F_{(y',A')}
are completely joined.

Orientation: for every ordered pair (B,B') of disjoint subsets of [m] choose an independent fair bit
f(B,B'). Fix for every edge of K a reference direction y→y'. Orient the edge (y,B)(y',B') from (y,B)
to (y',B') if f(B,B')=1 and the other way if f(B,B')=0. For an edge y→y' and an ordered pair (A,A')
of disjoint a-sets, the edges between F_{(y,A)} and F_{(y',A')} receive the distinct independent bits
f(B,B'), B⊂A, B'⊂A'. Whether condition (*) holds there depends only on f and (A,A'), *not on the edge
yy'*. So there are at most C(m,a)² ≤ m^{2a} events to consider, however large K is. Lemma 3 with
N=2^a and log2 E ≤ 2a log2 m gives an f for which (*) holds, with s in the role of m. Lemma 2
finishes the proof. ∎

**Lemma 6 (parameters).** Let ℓ ≥ 1 be an integer, a=2ℓ+4, 1 ≤ q < 2^ℓ and 1 ≤ m ≤ 2^ℓ a. With s as
in Lemma 5, 2^a > q(s−1).

*Proof.* 2^a=16·4^ℓ, so it suffices that s−1 ≤ 16·2^ℓ. We have log2 m ≤ ℓ+log2(2ℓ+4) ≤ 2ℓ+2, so
s−1 ≤ 2a+3+√(2a(2ℓ+2)) = 4ℓ+11+√((4ℓ+8)(2ℓ+2)) ≤ 4ℓ+11+√8(ℓ+2) < 6.83ℓ+16.7. This is below
16·2^ℓ for ℓ=1 (23.6<32), and increasing ℓ by 1 adds 6.83 on the left and at least 32 on the
right. ∎

### Part 1

**Lemma 7.** If χ(K) > q^{q+1} then χ(K×K_{q+1}) > q.

*Proof.* Let c be a q-colouring of K×K_{q+1}. Colour y∈V(K) by the function
f_y=c(y,·):[q+1]→[q]. Fewer than χ(K) functions exist, so some edge yy' of K has f_y=f_{y'}=f. By
pigeonhole f(i)=f(j) for some i≠j. Then (y,i)~(y',j) have the same colour, a contradiction. ∎

Let ℓ=⌈log2(q+1)⌉ ≥ 1, a=2ℓ+4, m=(q+1)a and t ≥ m. Put K'=M_{r_{t−m}}(…M_{r_1}(K)…). It contains K
(level 0 repeatedly), so χ(K')>q^{q+1}. KG(m,a) contains K_{q+1} (q+1 disjoint a-sets), so
χ(K'×KG(m,a)) ≥ χ(K'×K_{q+1}) > q. Here q<2^ℓ and m ≤ 2^ℓ a, so Lemmas 6, 5 and 4 give
δ(M_{r_t}(…M_{r_1}(K)…)) ≥ δ(K'∗m) > q. ∎

### Part 2

For a graph G with an edge, let P(G) (=Hom(K_2,G)) be the poset of pairs (A,B) of nonempty subsets of
V(G) with all of A joined to all of B, ordered by componentwise inclusion, with the free involution
(A,B)↦(B,A). Let coind(G) be the largest d for which there is a Z_2-map S^d→|P(G)|.

Facts used:

* (F1) χ(G) ≥ coind(G)+2. (A proper q-colouring induces a Z_2-map |P(G)|→|P(K_q)|, and |P(K_q)| is
  Z_2-homeomorphic to S^{q−2}: Babson–Kozlov, *Complexes of graph homomorphisms*, Israel J. Math. 152
  (2006). Then use Borsuk–Ulam.)
* (F2) coind(KG(m,a)) ≥ m−2a for m ≥ 2a. (Lovász, *Kneser's conjecture, chromatic number, and
  homotopy*, JCTA 25 (1978): the neighbourhood complex, which is homotopy equivalent to P(G), is
  (m−2a−1)-connected. A free Z_2-complex that is (d−1)-connected admits a Z_2-map from S^d.)
* (F3) coind(G×H) ≥ min(coind G, coind H). (The map ((A,B),(A',B'))↦(A×A',B×B') is an order-preserving
  Z_2-map P(G)×P(H)→P(G×H). Combine Z_2-maps from S^d into both factors.)
* (F4) coind(M_r(G)) ≥ coind(G)+1. This is known (Csorba, *Homotopy types of box complexes*,
  Combinatorica 27 (2007)); a direct proof follows.

*Proof of (F4).* Write A_i=A×{i}. Consider the following maps P(G)→P(M_r(G)), each order-preserving
and each pointwise comparable with the next:
(A_0,B_0) ≤ (A_0,B_0∪B_1) ≥ (A_0,B_1) ≤ (A_0∪A_2,B_1) ≥ (A_2,B_1) ≤ (A_2,B_1∪B_3) ≥ (A_2,B_3) ≤ …,
raising alternately the two coordinates by two levels, until one coordinate is at level r−1 and the
other at level r−2. All these pairs are completely joined, since only levels {0,0} or {i,i+1} meet.
If B is the coordinate at level r−1, continue with
(A_{r−2},B_{r−1}) ≤ (A_{r−2}∪{w},B_{r−1}) ≥ ({w},B_{r−1}) ≤ ({w},V(G)×{r−1}), a constant map. The case
where A is at level r−1 is symmetric. Pointwise comparable order-preserving maps are homotopic. So the
Z_2-map j:(A,B)↦(A_0,B_0) is (non-equivariantly) null-homotopic, i.e. it extends to a map h from the
cone over |P(G)|. Let σ denote the involutions. Use h on one cone of the suspension of |P(G)| and
σ∘h∘σ on the other. These agree on |P(G)| because j is equivariant, so they define a Z_2-map
susp|P(G)|→|P(M_r(G))|, where the suspension carries the involution that also exchanges the two cones.
Precompose with the suspension S^{d+1}→susp|P(G)| of a Z_2-map S^d→|P(G)|. ∎

*Proof of Part 2.* Let t ≥ 2, ℓ=⌈log2 t⌉ ≥ 1, a=2ℓ+4. The claimed bound is ⌊t/2⌋−a+2. If ⌊t/2⌋<a, it
is at most 1 and trivial. Let ⌊t/2⌋ ≥ a, and put m=⌈t/2⌉+a, so 2a ≤ m ≤ t. Let
K=M_{r_{t−m}}(…M_{r_1}(K_2)…). P(K_2) consists of two points swapped by the involution, so
coind(K_2)=0 and by (F4) coind(K) ≥ t−m=⌊t/2⌋−a. By (F2) coind(KG(m,a)) ≥ m−2a=⌈t/2⌉−a. By (F3) and
(F1), χ(K×KG(m,a)) ≥ ⌊t/2⌋−a+2. Put q=⌊t/2⌋−a+1 ≥ 1. Then q<t ≤ 2^ℓ and m ≤ t ≤ 2^ℓ a, so Lemmas 6, 5
and 4 give δ(M_{r_t}(…M_{r_1}(K_2)…)) ≥ δ(K∗m) ≥ q+1 = ⌊t/2⌋−2⌈log2 t⌉−2. ∎

That χ=t+2 follows from (F1) and (F4) for the lower bound. For the upper bound, a proper c-colouring φ
of G extends to a proper (c+1)-colouring of M_r(G): use φ(u) on (u,i) for i ≤ r−2, a new colour on
level r−1, and colour φ(u_0) on w for any fixed u_0. (Level r−1 is independent as r ≥ 2.)

*Remark.* By Tardif's formula (*Fractional chromatic numbers of cones over graphs*, J. Graph Theory 38
(2001)), χ_f(M_r(G)) = χ_f(G)+1/Σ_{i<r}(χ_f(G)−1)^i ≤ χ_f(G)+1/r. So with r_i growing fast, χ_f stays
below 2+η for any prescribed η>0 while δ → ∞. These examples too are out of reach of χ_f-based bounds.

---

`check.py` is a sanity check only (small containments, χ of small Schrijver graphs, the numerical
inequalities). No proof depends on it.
