# Partial result for Erdős Problem 567 (the graph H_5)

## What is proved

Let γ_r = 5/4 − (1/4)·3^{−(r−2)} for r ≥ 2. So γ_2 = 1, γ_3 = 7/6, γ_4 = 11/9, …, increasing
to 5/4, and 3γ_r = 5/2 + γ_{r−1} for r ≥ 3.

**Theorem.** Let r ≥ 2, m ≥ 1, ℓ = log_2(4m). If H has at most m edges, no isolated vertices and
chromatic number at most r, then

  R(H_5, H) ≤ 2^{14} ℓ m^{γ_r} + 1.

For example R(H_5, H) = O(m^{7/6} log m) for every 3-colourable H, and
R(H_5, K_{n,n,n}) = O(n^{7/3} log n).

**What this does not do.** Problem 567 asks for O(m) for *every* H, for H_5, K_{3,3} and Q_3.
The theorem concerns H_5 only, is not linear, and its exponent tends to 5/4 as r grows, so it
gives nothing better than the known general bound (exponent 5/4) when χ(H) is unbounded, in
particular for H = K_n. Nothing is proved here about K_{3,3} or Q_3. For r = 2 the theorem is
weaker by a logarithm than the theorem of Bradač–Gishboliner–Sudakov (arXiv:2202.10388), which
gives O(m); that case is included only so that the proof is self-contained. As far as the
literature listed in `prior_art.md` shows, the cases r ≥ 3 are new: the best general bound there
is O(m^{5/4}/log^{5/2}(2m)), claimed in the repository Javilop/erdos-567-subdivision and not
reviewed. I have not made any further literature search.

## Conventions

"Red" graph: a graph G containing no H_5 as a (not necessarily induced) subgraph. "H embeds in
the complement of G" means there is an injection φ of V(H) into V(G) such that φ(x)φ(y) is a
non-edge of G for each edge xy of H. We must show that this happens whenever
|V(G)| ≥ 2^{14} ℓ m^{γ_r}.

Let 𝓗_r(m) be the class of graphs with at most m edges, at most 2m vertices and chromatic number
at most r (isolated vertices allowed). A graph with at most m edges and no isolated vertices has at
most 2m vertices, so it suffices to prove:

> (P_r) If G is H_5-free, N = |V(G)| ≥ 2^{14} ℓ m^{γ_r} and H ∈ 𝓗_r(m), then H embeds in the
> complement of G.

## Local facts

Let H_5 be the cycle 1 2 3 4 5 with chords 13 and 24. Its edges are 12, 13, 15, 42, 43, 45 and
23. So H_5 is K_{2,3} with parts {1,4} and {2,3,5} together with the edge 23. Therefore, in an
H_5-free graph G:

**(F1)** If x ≠ y have two *adjacent* common neighbours u, w, then N(x) ∩ N(y) = {u, w}.
(A third common neighbour z would give H_5, with x, y as 1, 4, u, w as 2, 3 and z as 5.)

**(F2)** If uw is an edge, then N(u) ∩ N(w) induces a graph of maximum degree at most 1.
(If y in this set is adjacent to two others x, x', then x, x' have the adjacent common neighbours
u, w and the third common neighbour y, contradicting (F1).)

## Proof of (P_r)

We use induction on r, treating r = 2 directly. Suppose (P_r) fails for G and H. Note
N ≥ 2^{14} ℓ m, as γ_r ≥ 1. For U ⊆ V(G) let Δ(U) be the maximum degree of G[U]. Put
δ = 1/(4ℓ); note ℓ ≥ 2, so δ ≤ 1/8.

**Step 0 (greedy).** *If |U| ≥ 4m, then Δ(U) > |U| / (4√(2m)).*

Suppose not. Embed the vertices of H into U one at a time in order of decreasing degree. If the
current vertex z has b earlier neighbours, these each have degree at least deg z ≥ b, so b² ≤ 2m.
Its image must avoid fewer than 2m used vertices and at most √(2m)·Δ(U) ≤ |U|/4 red neighbours of
images of earlier neighbours. As 2m ≤ |U|/2, a choice exists. So H embeds, a contradiction.

**Step 1 (regularisation).** *There is U with M := |U| ≥ N/2 such that, with Δ := Δ(U), the set
S of vertices of U having degree at least Δ/4 in G[U] satisfies |S| ≥ δM.*

Let U_0 = V(G). Given U_i, stop if it has the required property |S| ≥ δ|U_i|; otherwise delete
from U_i all vertices of degree at least Δ(U_i)/4 to get U_{i+1}. Then
|U_{i+1}| ≥ (1−δ)|U_i| and Δ(U_{i+1}) < Δ(U_i)/4, so ρ_i := Δ(U_i)/|U_i| satisfies
ρ_{i+1} < ρ_i/(4(1−δ)) ≤ ρ_i/2, and ρ_0 < 1. For i ≤ 2ℓ we have
|U_i| ≥ (1 − iδ)N ≥ N/2 ≥ 4m, so Step 0 gives 2^{−i} ≥ ρ_i > 1/(4√(2m)), that is
i < 5/2 + (log_2 m)/2 = 3/2 + ℓ/2 ≤ 2ℓ − 1. (The last inequality holds since ℓ ≥ 2.) Hence the
process stops at some i < 2ℓ − 1, and there |U_i| ≥ N/2.

Fix this U. From now on all neighbourhoods and degrees are in G[U]. We have

 (1) M ≥ 2^{13} ℓ m^{γ_r} ≥ 2^{13} ℓ m,   (2) Δ > M/(4√(2m)) > 0.

**Step 2 (the core).** Let t = M/(4Δ), K = {z ∈ V(H): deg_H z ≥ t}, and κ = 8mΔ/M. As t > 0 and
the degrees sum to at most 2m, |K| ≤ 2m/t = κ.

*H[K] does not embed in the complement of G[U].* Otherwise extend such an embedding greedily to
the other vertices of H, in any order. Each has fewer than t earlier neighbours, so its image must
avoid fewer than tΔ = M/4 red neighbours and fewer than 2m ≤ M/2 used vertices, and a choice
exists. Then H embeds, a contradiction.

In particular K is nonempty, and G[U] has no independent set of size |K|. Thus every independent
set of G[U] has size less than κ, and κ ≥ 1.

**Step 3 (many tips).** For v ∈ S let p = |N(v)| ≥ Δ/4. By (1),

 (3) p/κ ≥ M/(32m) ≥ 4.

Let D be the average degree of G[N(v)]. Turán's theorem gives an independent set of size at least
p/(D+1), so p/(D+1) < κ and D > p/κ − 1 ≥ p/(2κ) ≥ M/(64m). Hence

 (4) e(G[N(v)]) = pD/2 ≥ ΔM/(2^9 m) for every v ∈ S.

For an edge uw of G[U] let c_{uw} = |S ∩ N(u) ∩ N(w)|. Then
X := Σ_{uw} c_{uw} = Σ_{v∈S} e(G[N(v)]) ≥ |S| ΔM/(2^9 m). The number of edges of G[U] is at most
MΔ/2 and |S| ≥ δM, so the average c̄ of c_{uw} over the edges satisfies

 (5) c̄ ≥ δM/(2^8 m) = M/(2^{10} ℓ m) ≥ 8.

For v ∈ S let T(v) be the set of y ∈ S, y ≠ v, with y not adjacent to v, such that v and y have
two adjacent common neighbours in U. By (F1), for each y ∈ T(v) we have |N(v) ∩ N(y)| = 2, and
the pair {v,y} arises from exactly one edge uw. By (F2), the set S ∩ N(u) ∩ N(w) contains at least
c_{uw}(c_{uw} − 2) ordered pairs of distinct non-adjacent vertices (this is trivially true also
when c_{uw} ≤ 2). By convexity of c(c−2),

 Σ_{v∈S} |T(v)| ≥ Σ_{uw} c_{uw}(c_{uw} − 2) ≥ X(c̄ − 2) ≥ X c̄/2.

Hence some v ∈ S satisfies

 (6) |T(v)| ≥ (ΔM/(2^9 m)) · (M/(2^{11} ℓ m)) = ΔM² / (2^{20} ℓ m²).

**Step 4 (splitting off one colour class).** Fix this v, p = |N(v)| and a = |K| ≤ κ ≤ p/4. Choose
A ⊆ N(v) with |A| = a uniformly at random. Each y ∈ T(v) has exactly two neighbours in N(v), and
A avoids both with probability

 (p−a)(p−a−1)/(p(p−1)) ≥ (3/4)·(3p/4 − 1)/(p − 1) ≥ (3/4)·(2/3) = 1/2,

because p ≥ 4a ≥ 4 and (3p/4 − 1)/(p − 1) is increasing in p. So for some A the set B of those
y ∈ T(v) with no neighbour in A has |B| ≥ |T(v)|/2. The sets A and B are disjoint, since
T(v) ∩ N(v) = ∅, and there are no edges of G between them.

Take a proper colouring of H[K] with colour classes X_1, …, X_r (some may be empty). Any injection
of X_1 into A, which exists since |A| = |K|, combined with any embedding of H[K∖X_1] into the
complement of G[B], is an embedding of H[K] in the complement of G[U]. By Step 2 this is
impossible. So H[K∖X_1] does not embed in the complement of G[B].

*Case r = 2.* H[K∖X_1] has no edges and at most κ vertices, so |B| < κ and
|T(v)| < 2κ = 16mΔ/M. With (6) this gives M³ < 2^{24} ℓ m³, contradicting (1), which gives
M³ ≥ 2^{39} ℓ³ m³.

*Case r ≥ 3.* H[K∖X_1] ∈ 𝓗_{r−1}(m), so (P_{r−1}) applied to G[B] gives
|B| < 2^{14} ℓ m^{γ_{r−1}}, whence |T(v)| < 2^{15} ℓ m^{γ_{r−1}}. With (6),
ΔM² < 2^{35} ℓ² m^{2+γ_{r−1}}. By (2), M³ < 4√(2m)·ΔM² < 2^{38} ℓ² m^{5/2+γ_{r−1}}
= 2^{38} ℓ² m^{3γ_r}. But (1) gives M³ ≥ 2^{39} ℓ³ m^{3γ_r}, a contradiction. ∎

## Remarks

* The constant does not depend on r.
* The same argument with a general remainder: if I is an independent set of H, the bound
  M³ ≤ C ℓ m^{5/2} · max_K R(H_5, H[K∖I]) + (C ℓ m)³ holds, with K running over vertex subsets.
  Putting in the trivial fixed point R(H_5, ·) ≈ m^{γ} gives γ = 5/4, so for unbounded χ the
  method returns the known exponent and no more.
* `check_lemmas.py` checks (F1), (F2) and the inequality Σ|T(v)| ≥ Σ c(c−2) on random H_5-free
  graphs. It is a sanity check, not part of the proof.
