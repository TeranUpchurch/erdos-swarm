# Problem 568: reduction to 2-connected G (known result, kept for reference)

**Status.** Problem 568 is open. Theorems 1–3 and Corollaries 4–5 are correct but **not new**: `research.md`
reports that vertex gluing and the reduction to blocks are in Bradač–Gishboliner–Sudakov (arXiv 2202.10388,
Lemma 5.3 and Corollary 5) and are listed as earlier results by Balister–Schelp–Simonovits.

**Conventions.** Graphs are finite and simple. R(G,H) is the least N such that every graph Γ on N
vertices contains G or has complement containing H; "contains" means as a not necessarily induced
subgraph. G is *size-linear* if R(G,H) ≤ C_G·e(H) for every H with e(H) ≥ 1 and no isolated vertices.
The question: for fixed G, does R(G,K_n)=O(n²) (with R(G,T_n)=O(n)) imply that G is size-linear?

## Theorem 1 (gluing at a vertex)
Let G₁, G₂ have a+1 and b+1 vertices, a,b ≥ 1, with roots x₁, x₂. Let G be obtained from disjoint
copies by identifying x₁ with x₂. Then for every graph H

  R(G,H) ≤ (2ab+1)·R(G₁,H) + R(G₂,H).

**Proof.** Let Γ be G-free with vertex set V, and suppose H is not in the complement of Γ. For u∈V let
F_u be the family of a-sets A ⊆ V∖{u} such that Γ[A∪{u}] contains a copy of G₁ with x₁ at u.
Call u *rich* if F_u contains b+1 pairwise disjoint sets, and *poor* otherwise.

*Rich vertices.* Let W be the set of rich vertices. Γ[W] is G₂-free. Otherwise take a copy of G₂ in
Γ[W] with x₂ at u. Its other b vertices meet at most b of the b+1 disjoint sets in F_u, so some A∈F_u
is disjoint from the copy. The copy together with the G₁ on A∪{u} is a copy of G in Γ, a contradiction.
The complement of Γ[W] has no H, so |W| < R(G₂,H).

*Poor vertices.* Let P = V∖W. For u∈P take a maximal pairwise disjoint subfamily of F_u. It has at most
b members; let T_u be their union. Then |T_u| ≤ ab, u∉T_u, and by maximality every member of F_u meets
T_u. (If F_u is empty, T_u is empty and this holds vacuously.) Let D be the graph on P joining u to every
w∈T_u∩P. Any s vertices of D span at most ab·s edges, because each edge is charged to an endpoint u with
the other endpoint in T_u. So every subgraph of D has a vertex of degree ≤ 2ab, and D has a proper
colouring with 2ab+1 colours. Let Q be a colour class. If Γ[Q] contained G₁ with x₁ at u, its other
vertices would form A∈F_u with A⊆Q. A meets T_u in some w, and then uw is an edge of D inside Q, a
contradiction. So Γ[Q] is G₁-free and its complement has no H, giving |Q| < R(G₁,H).

Hence |V| < (2ab+1)·R(G₁,H) + R(G₂,H). ∎

## Theorem 2 (disjoint unions)
R(G₁∪G₂,H) ≤ R(G₁,H) + R(G₂,H) + v(G₁) for vertex-disjoint G₁, G₂.

**Proof.** In a graph Γ on that many vertices whose complement has no H, there is a copy of G₁. Delete its
vertices; at least R(G₂,H) vertices remain, so there is a copy of G₂ disjoint from the first. ∎

## Theorem 3 (blocks determine R(G,·) up to a constant)
Let G have at least one edge, and let B₁,…,B_k be its blocks that contain an edge (maximal 2-connected
subgraphs, and bridges K₂). There is C=C(G) such that for every H with at least one edge and no isolated
vertices

  max_i R(B_i,H) ≤ R(G,H) ≤ C·max_i R(B_i,H).

**Proof.** The lower bound is monotonicity. For the upper bound, first let G be connected and induct on k.
If k ≥ 2, take a leaf block B of the block-cut tree, meeting the rest in one cut vertex x. Then G is B
glued at x to the connected graph G' formed by the other blocks. Apply Theorem 1 and induction. For
disconnected G, add components by Theorem 2. The additive constants, and components K₁ (R(K₁,H)=1), are
absorbed since R(B_i,H) ≥ R(K₂,H) = v(H) ≥ 1. ∎

## Consequences

**Corollary 4.** A graph G with at least one edge is size-linear if and only if every B_i is.

**Corollary 5 (reduction of Problem 568).** The answer to Problem 568 is "yes" for all G if and only if it
is "yes" for all 2-connected G.

*Proof.* Suppose it holds for 2-connected graphs, and let R(G,K_n)=O(n²). If G has no edges, then
R(G,H) ≤ v(G) and G is size-linear. Otherwise each block B satisfies R(B,K_n) ≤ R(G,K_n)=O(n²) and
R(B,T_n) ≤ R(G,T_n)=O(n). So every 2-connected block is size-linear by assumption. A block K₂ is
size-linear because R(K₂,H)=v(H) ≤ 2e(H). Corollary 4 finishes the proof. The converse is trivial. ∎

So a vertex-minimal counterexample G is 2-connected. It also satisfies e(F) ≤ 2v(F)−3 for every subgraph F
with v(F) ≥ 2. For v(F) ≤ 3 this is trivial. If v=v(F) ≥ 4 and e(F) ≥ 2v−2, delete edges to reach exactly
e=2v−2; Spencer's bound R(F,K_n) ≥ c(n/log n)^{(e−1)/(v−2)} (J. Spencer, Asymptotic lower bounds for Ramsey
functions, Discrete Math. 20 (1977) 69–76; cited from memory) has exponent 2+1/(v−2) > 2, contradicting
R(G,K_n)=O(n²). This edge restriction is already known; the 2-connectivity is what Corollary 5 adds.

**Corollary 6 (examples using published theorems).** G is size-linear whenever each block B satisfies
e(B) ≤ v(B)+1 (Erdős–Faudree–Rousseau–Schelp 1993) or is a subdivision of K₄ on at least 6 vertices
(Bradač–Gishboliner–Sudakov, arXiv 2202.10388). Such G can have e(G)−v(G) arbitrarily large and can
contain K₄-minors. These two cited theorems were taken from `prior_art.md`, not re-read. Theorems 1–3 and
Corollaries 4–5 do not use them.

## What remains
Problem 568 itself is **open**. Nothing here handles a 2-connected G that is not already known to be
size-linear, so no 2-connected case is newly settled.

## Novelty caveat
Settled in round 2: this is known (see Status above). Do not present it as new progress.

## Computation
None is used in the proof. `check.py` checks the rich/poor decomposition on random G-free graphs with 13
vertices for six gluings, and all assertions passed. Rich vertices occurred only for K₂·K₃ and in two
C₄·K₃ samples, so the rich case was tested lightly.
