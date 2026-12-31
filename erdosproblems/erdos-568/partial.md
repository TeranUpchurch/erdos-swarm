# Problem 568: partial results

Part I (blocks) is known material kept for reference. Part II (round 3) is about G=K4*, the smallest graph for
which 568 is undecided, and about the limits of the clique hypothesis used alone. Problem 568 remains open.

# Part I: reduction to 2-connected G (known)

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

# Part II (round 3)

K4* is K4 with one edge subdivided once (5 vertices, 7 edges). H always has m ≥ 1 edges and no isolated
vertices, so v(H) ≤ 2m. Γ is the host graph; "H embeds" means that the complement of Γ contains H.
Δ is maximum degree, N(x) a neighbourhood in Γ, codeg(x,y)=|N(x)∩N(y)|.
We embed H greedily: a vertex h of H can be put in a set S as long as fewer than |S| vertices of S are
*blocked*, i.e. already used or Γ-adjacent to the image of an already embedded neighbour of h.
Turán: a graph on n vertices with maximum degree at most T has an independent set of size ≥ n/(T+1).

**Results.**
- Theorem 9 (unconditional). R(K4*,H) ≤ 2700·m^{5/4} for every H. Also R(K4*,H)=O_K(m) if deleting at most
  K·m^{1/3} vertices of H leaves a K·m^{1/3}-degenerate graph.
- Theorem 12. If R(K4*,K_n)=O(n²), then R(K4*,H)=O(m^{13/12}(log m)^{3/2}) for every H.
- Theorem 13 (barrier). The property α(Γ[S]) ≥ |S|^{1/2−o(1)} for all S does not by itself give any bound
  below N=m^{3/2−o(1)}. So a proof of 568 must use G-freeness beyond that property, or use the property with
  constant (not merely m^{o(1)}) losses.
- Theorem 14. If ex(n,G−z)=O(n^{1+γ}) for some vertex z and 0<γ ≤ 1/2, then R(G,H)=O(m^{1/2+1/(2−2γ)}), and
  R(G,H)=O(m^{3/4+1/(4−4γ)}log m) if also R(G,K_n)=O(n²). For subgraphs of K₁+C_{2k} the conditional exponent is
  1+1/(4(k−1)).

## Lemma 7
Let Γ be K4*-free and let a≠b be common neighbours of both ends of an edge vw. Then N(a)∩N(b)={v,w}.
Hence Σ_{edges vw} C(codeg(v,w),2) ≤ #{unordered pairs {a,b} : codeg(a,b)=2}.

**Proof.** If s∉{v,w} were another common neighbour of a and b, then vw,va,vb,wa,wb and the path a‑s‑b would
form K4*. So {a,b} has codegree exactly 2 and determines the edge vw. ∎

## Lemma 8 (large degrees are harmless; unconditional)
Let Γ be K4*-free on N ≥ 512m vertices. Then either H embeds, or Γ has an induced subgraph on at least N/2
vertices with maximum degree less than 24(mN)^{1/3}.

**Proof.** *Claim.* Let Γ' be an induced subgraph on N' ≥ N/2 vertices with Δ(Γ')<2D, where D³ ≥ 1600mN, and
let X be its set of vertices of degree ≥ D. If |X| ≥ 700mN²/D³, then H embeds.

Work in Γ'. Note D² ≥ 1600^{2/3}(512m²)^{2/3} ≥ 400m. For x∈X and w∈N(x) put c_w=codeg(x,w), the degree of w
in Γ'[N(x)]. Summing over x∈X counts each edge at most twice, so by Lemma 7
Σ_{x∈X}Σ_{w∈N(x)} C(c_w,2) ≤ 2C(N,2) ≤ N². Fix x∈X with Σ_w C(c_w,2) ≤ N²/|X| ≤ D³/(700m), and let δ=|N(x)|, so
D ≤ δ < 2D. As c² ≤ 4C(c,2)+1 for integers c ≥ 0, the mean t² of c_w² satisfies t² ≤ 4D²/(700m)+1.
Let U={w∈N(x): c_w ≤ 2t}. By Markov |U| ≥ 3δ/4 ≥ 3D/4, and Γ[U] has maximum degree at most T=2t, with
T² ≤ 16D²/(700m)+4. So (T+1)² ≤ 2T²+2 ≤ 32D²/(700m)+10 ≤ 3D²/(32m), using D² ≥ 400m.

Let B be the set of vertices of H of degree more than N/(32D). Then |B| ≤ 64mD/N ≤ D/8. Embed B in U in order
of decreasing degree in H. Let k₀=⌊3D/(4(T+1))⌋; since T+1 ≤ 0.31D/√m, this is ≥ 3D/(8(T+1)) ≥ 1. Put the first
min(|B|,k₀) vertices in an independent k₀-subset of U. Any other vertex of B has degree ≤ 2m/k₀, so it has at
most (2m/k₀)T+|B| ≤ 16m(T+1)²/(3D)+D/8 ≤ D/2+D/8 < |U| blocked vertices in U. So B embeds in U. Every
remaining vertex of H has degree ≤ N/(32D), so at most (N/(32D))·2D+2m ≤ N/16+N/256 < N' vertices of Γ' are
blocked, and the embedding finishes. This proves the claim.

Let D_*=2^j be the least power of two with D_*³ ≥ 1600mN, so D_* ≤ 2(1600mN)^{1/3} < 24(mN)^{1/3}. For D=2^i,
from the first i with 2^{i+1}>N down to i=j, delete from the current graph all vertices of degree ≥ D, unless
the claim applies. If it never applies, we delete fewer than Σ_{i≥j}700mN²/8^i ≤ 800mN²/D_*³ ≤ N/2 vertices
(so the graph always had at least N/2 vertices, as the claim requires), and the final maximum degree is
less than D_*. ∎

## Theorem 9
(a) R(K4*,H) ≤ 2700·m^{5/4} for every H (up to rounding up).
(b) Let K ≥ 1. If some Z⊆V(H) with |Z| ≤ Km^{1/3} has H−Z Km^{1/3}-degenerate, then
R(K4*,H) ≤ ⌈(192K)^{3/2}m⌉.

**Proof.** Let Γ be K4*-free on N vertices. Apply Lemma 8 and assume H does not embed; we get Γ' on N' ≥ N/2
vertices with Δ<D':=24(mN)^{1/3}.

(a) With N ≥ 2700m^{5/4} we have N^{2/3} ≥ 192m^{5/6}, that is, D' ≤ N/(8√m). Γ' has an independent set of size
≥ N'/D' ≥ 4√m ≥ ⌈√m⌉ (Δ<D' gives Δ+1 ≤ D' after rounding D' to the power of two D_* in Lemma 8). Put the ⌈√m⌉
vertices of largest degree there. The others have degree ≤ 2√m and at most 2√m·D'+2m ≤ N/4+2m < N/2 vertices
are blocked.

(b) Let N=Cm with C ≥ (192K)^{3/2}. The independent set has size ≥ N/(2D') = C^{2/3}m^{1/3}/48 ≥ Km^{1/3}; put Z
there. Embed H−Z in an order where each vertex has at most Km^{1/3} earlier neighbours in H−Z. At most
2Km^{1/3}D'+2m = 48KC^{1/3}m+2m ≤ Cm/4+2m < Cm/2 vertices are blocked. ∎

## Lemma 10 (under the clique hypothesis)
Suppose R(K4*,K_n) ≤ An² for all n, with A ≥ 1 an integer. Let Γ be K4*-free on N vertices, ℓ=log₂N,
N ≥ 2^{15}ℓ²m, and m ≥ m₀(A). Then either H embeds, or Γ has an induced subgraph on at least N/2 vertices with
maximum degree less than 400ℓA^{1/3}m^{2/3}.

**Proof.** Let D_* be the least power of two with D_* ≥ 200ℓA^{1/3}m^{2/3}. Run D=2^i downwards to D_* as in Lemma 8.
At each step the current graph Γ' has Δ(Γ')<2D; let X be its set of vertices of degree ≥ D. If |X|<N/(4ℓ),
delete X. There are at most ℓ+1 steps, so at most (ℓ+1)N/(4ℓ) ≤ N/2 vertices are deleted. If we never stop, the
final maximum degree is less than D_*<400ℓA^{1/3}m^{2/3}. Suppose instead that |X| ≥ N/(4ℓ) at some step. We show
that H embeds.

*Regular part.* e=e(Γ') ≥ ND/(8ℓ). Repeatedly delete vertices of degree below e/(2N). Fewer than e/2 edges are
lost, so a nonempty W remains with minimum degree ≥ e/(2N) ≥ D/(16ℓ), e(W) ≥ ND/(16ℓ), and, as Δ<2D,
|W| ≥ N/(16ℓ). Work in Γ[W] from now on, and let w=|W|.

*Choice of x.* Let s_x=#{y∈W: codeg(x,y)=2}. By Lemma 7, Σ_xΣ_{y∈N(x)}C(codeg(x,y),2) ≤ Σ_x s_x. Fix x with
Σ_{y∈N(x)}C(codeg(x,y),2) ≤ s:=s_x, and let δ=|N(x)|, so D/(16ℓ) ≤ δ<2D. As in Lemma 8 there is U⊆N(x) with
|U| ≥ 3δ/4 and Δ(Γ[U]) ≤ T, where T²=16s/δ+4. Also δ ≥ 12A^{1/3}m^{2/3}.

*Large-degree vertices of H.* Let B be the set of vertices of H of degree more than w/(8D). Then
|B| ≤ 16mD/w ≤ 256ℓmD/N ≤ D/(128ℓ) ≤ δ/8. We embed B in decreasing order of degree.

Case s ≤ 4δ. Then T ≤ 8.25, and U has an independent set of size ≥ (3δ/4)/9.25 ≥ δ/13. Put the first
min(|B|,⌊δ/13⌋) vertices of B there and the rest in U. The latter have degree ≤ 52m/δ, so at most
429m/δ+δ/8 ≤ δ/2+δ/8<|U| vertices of U are blocked, because δ² ≥ 144m^{4/3} ≥ 858m for m ≥ m₀.

Case s>4δ. Let Y={y∈W: codeg(x,y)=2}∖N(x), so |Y| ≥ 3s/4, and every y∈Y has exactly two neighbours in N(x).
By hypothesis Y contains an independent set J of size j=⌊(3s/(4A))^{1/2}⌋ ≥ 0.43(s/A)^{1/2} (s is large for m ≥ m₀).
Put the first min(|B|,j) vertices of B in J, and the rest in U. The latter have degree ≤ 2m/j, and every
vertex used so far has at most max(T,2)=T neighbours in U. Now T² ≤ 17s/δ, so
4mT/δ ≤ 16.5·m·s^{1/2}/δ^{3/2} ≤ 0.43(s/A)^{1/2} ≤ j, because δ^{3/2} ≥ 41A^{1/2}m. So the number of blocked vertices
of U is at most (2m/j)T+δ/8 ≤ δ/2+δ/8<|U|.

*The rest of H* has degrees ≤ w/(8D). At most (w/(8D))·2D+2m=w/4+2m<w vertices of W are blocked. So H embeds. ∎

## Lemma 11 (container restriction; standard Kleitman–Winston argument)
Let A,k ≥ 1 be integers, M=Ak², and let Γ be a graph on N ≥ 6M vertices in which every M-set contains an
independent k-set. Let 0<β<1, and q=⌈(1/β)ln N⌉+1, and suppose k ≥ q·ln N and q ≤ k/2. Then there is U⊆V(Γ)
with |U| ≥ u:=N/(30Ak) and Δ(Γ[U])<β|U|.

**Proof.** Suppose Δ(Γ[U]) ≥ β|U| whenever |U| ≥ u. For an independent k-set I start with S=V and an empty
fingerprint F. While |S| ≥ u, take the maximum-degree vertex v of Γ[S] (first in a fixed order). If v∉I, remove v
from S. If v∈I, add v to F and remove v and N(v) from S. The second step multiplies |S| by at most 1−β and no
vertex of I∖F ever leaves S. After q−1 ≥ (1/β)ln N such steps |S| ≤ N·e^{−ln N}=1. Also N ≥ 6 gives ln N>1.79 and
q ≥ 3, so k ≥ 6 and u ≥ 6Ak²/(30Ak)=k/5>1. Hence the process stops with |F| ≤ q. The final S depends only on F,
|S|<u, and I∖F⊆S. As 2eu/k=2eN/(30M)>1, the number of independent k-sets is at most
Σ_{i≤q}C(N,i)(eu/(k−i))^{k−i} ≤ (q+1)N^q(2eu/k)^k ≤ (4e²u/k)^k, where N^q ≤ e^k and q+1 ≤ 2^k.
On the other hand, averaging over M-sets gives at least C(N,k)/C(M,k) ≥ (N/M)^k independent k-sets. So
N/(Ak²) ≤ 4e²u/k=4e²N/(30Ak²), which is false since 4e²<30. ∎

## Theorem 12
If R(K4*,K_n) ≤ An² for all n, there is C_A such that every H with m ≥ 2 edges and no isolated vertices has

  R(K4*,H) ≤ C_A·m^{13/12}(log m)^{3/2}.

**Proof.** For bounded m enlarge C_A; let m be large. Let N=⌈C_A m^{13/12}(ln m)^{3/2}⌉, Γ K4*-free on N vertices, and
suppose H does not embed. Lemma 10 gives Γ' on N' ≥ N/2 vertices with Δ(Γ')<D₁:=400(log₂N)A^{1/3}m^{2/3}.

Apply Lemma 11 to Γ' with β=1/(16√m) and k=⌈q ln N'⌉. Then k ≤ 17√m·ln²N for large m, q ≤ k/2, and 6Ak²=O_A(m ln⁴m) is
less than N'. The hypothesis on M-sets holds because R(K4*,K_k) ≤ Ak². We get U with
|U| ≥ N'/(30Ak) ≥ N'/(510A√m ln²N) and Δ(Γ[U])<|U|/(16√m).

Let B be the set of vertices of H of degree more than N'/(8D₁), so |B| ≤ 16mD₁/N'. The inequality |B| ≤ |U|/4 follows
from N'² ≥ 32640·A·m^{3/2}D₁ln²N. The right side is O_A(m^{13/6}ln³m), so this holds if C_A is large. By Turán, U
has an independent set of size ≥ |U|/(|U|/(16√m)+1) ≥ min(|U|/2, 8√m) ≥ ⌈√m⌉ (for large m, |U| ≥ m^{0.55}). Put the
min(|B|,⌈√m⌉) vertices of B of largest degree there and the rest of B in U. The latter have degree ≤ 2√m, so
at most 2√m·|U|/(16√m)+|U|/4<|U| vertices of U are blocked. All other vertices of H have degree ≤ N'/(8D₁), and at most
N'/8+2m<N' vertices of Γ' are blocked. So H embeds, a contradiction. ∎

*Consequence with Part I.* By Theorem 3, the bounds of Theorems 9 and 12 hold up to a constant factor for every
G each of whose blocks is K4* or size-linear.

## Theorem 13 (what the clique hypothesis alone cannot give)
For every ε>0 there are arbitrarily large m, a graph H with at most m edges and no isolated vertices, and a
graph Γ on at least m^{3/2−ε} vertices, such that α(Γ[S]) ≥ |S|^{1/2}m^{−ε} for every nonempty S⊆V(Γ), but H is not
contained in the complement of Γ.

Every G-free host satisfies α(Γ[S]) ≥ c|S|^{1/2} if R(G,K_n)=O(n²). Theorem 13 says that an argument that uses
only this, and tolerates a loss m^{o(1)}, cannot prove R(G,H) ≤ m^{3/2−ε}. (The Γ below is dense, so it is not
G-free. This is not a counterexample to 568.)

**Proof.** Fix L ≥ 3, let a be a large integer, m₁=a^{2L}, N=a^{3L−2} and M=⌈(3L−2)/2⌉ (so M ≥ L for L ≥ 3).
All limits are a→∞ with L fixed; ln N=O_L(ln a).

*Partitions.* Let |V|=N and, for each *scale* i=1,…,M, take a function c_i:V→[a^i], uniformly at random and
independently. A *cell* for a set Y of scales is a nonempty intersection of one class of c_i for each i∈Y. By
Chernoff and a union bound over polynomially many cells we may fix c_1,…,c_M such that every cell for every Y
has at most 10·max(N·a^{−ΣY}, ln N) vertices, where ΣY is the sum of Y. For u≠v let y(u,v) be the largest i with
c_i(u)=c_i(v), and 0 if there is none.

*H.* Let P_1,…,P_L be disjoint with |P_i|=a^{2L−i}. For i<j join P_i to P_j randomly with probability
a^{i+j−2L} ≤ 1 (a^{2L} expected edges). Inside each P_i use probability a^{2i−2L} (about a^{2L}/2 expected edges). All
choices are independent. Let κ₀=1/(4L²). With high probability e(H) ≤ 2L²m₁, and the following holds for all i ≤ j:

(1) for every injection f:P_i∪P_j→V, if at least a κ₀ fraction of the pairs in P_i×P_j (unordered pairs in P_i
if i=j) satisfy y(f(p),f(p'))<i, then at least κ₀m₁/8 edges of H are such pairs.

For fixed f the expected number of such edges is at least κ₀m₁/3, so failure has probability
≤ exp(−c_Lm₁), and there are at most N^{2|P_i|}=exp(O_L(a^{2L−i}ln a)) maps f. As i ≥ 1 the union bound works. Fix
such an H and delete its isolated vertices at the end (this does not affect whether it embeds, because
v(H) ≤ N).

*Γ.* Join u,v∈V independently with probability ½a^{−y(u,v)}.

*Independent sets.* With high probability, for every scale i∈{0,…,M} and every nonempty S' inside one class of
c_i (S'⊆V arbitrary if i=0), e(Γ[S']) ≤ 10max(|S'|²a^{−i},|S'|ln N). Indeed pairs in S' have y ≥ i, so the mean is at most
|S'|²a^{−i}/4, and P(X ≥ R) ≤ (eμ/R)^R gives failure probability ≤ (e/40)^{10|S'|ln N} ≤ N^{−20|S'|}; sum over S' and i. By
Turán, α(Γ[S']) ≥ |S'|/(2e(Γ[S'])/|S'|+1) ≥ min(a^i,|S'|/ln N)/21. Given S, let i=⌊log_a|S|^{1/2}⌋ ≤ M, and let S' be a
largest intersection of S with a class of c_i. Then a^i>|S|^{1/2}/a and |S'| ≥ |S|a^{−i} ≥ |S|^{1/2}, so
α(Γ[S]) ≥ |S|^{1/2}/(21a·ln N) ≥ |S|^{1/2}/a² for large a.

*H does not embed.* Fix i ≤ j and an injection f:P_i∪P_j→V that has at least a κ₀ fraction of pairs with y<i. By
(1) at least κ₀m₁/8 edges of H go to distinct pairs of V, each a Γ-edge with probability ≥ ½a^{−(i−1)}. The
probability that none is an edge is ≤ exp(−κ₀a^{2L−i+1}/16). There are ≤ exp(O_L(a^{2L−i}ln a)) maps f, so with high
probability Γ is such that no such f embeds H[P_i∪P_j] (edges between P_i and P_j, or inside P_i if i=j) in the
complement. Fix Γ with this and the previous property.

Suppose f embeds H in the complement of Γ. Then for all i ≤ j all but a κ₀ fraction of the pairs satisfy
y(f(p),f(p')) ≥ i. Pick u_i,u_i'∈P_i uniformly and independently for i=1,…,L. With probability at least
1−L²κ₀−o(1) ≥ 1/2, the numbers y_{ij}=y(f(u_i),f(u_j)) (i<j) and y_{ii}=y(f(u_i),f(u_i')) satisfy y_{ij} ≥ min(i,j) for
all i,j (put y_{ji}=y_{ij}). There are at most M^{L²} patterns, so some fixed pattern (y_{ij}) has probability at least
κ=1/(2M^{L²}). Let Y_i={y_{ij}: 1 ≤ j ≤ L}. For each i, fix the other 2L−1 chosen vertices so that the conditional
probability of the pattern is ≥ κ. Then at least κ|P_i| vertices of f(P_i) lie in one cell for Y_i. Hence
κa^{2L−i} ≤ 10max(a^{3L−2−ΣY_i},ln N). As 2L−i ≥ L, for large a this forces

(2) ΣY_i ≤ L−2+i for i=1,…,L, while y_{ij}∈Y_i∩Y_j and y_{ij} ≥ min(i,j).

Call a scale *big* if it is ≥ L. Y_L contains the big scale y_{LL}. Let i be least such that Y_i contains a big
scale z. If i=1, then L ≤ ΣY_1 ≤ L−1, a contradiction. If i ≥ 2, then Y_{i−1} has no big scale, so z'=y_{i−1,i}∈Y_i is
not big, z'≠z, and z' ≥ i−1. So L+i−1 ≤ ΣY_i ≤ L−2+i, a contradiction. So H does not embed.

*Parameters.* Let m=⌈2L²a^{2L}⌉ ≥ e(H). Then N=a^{3L−2}=m₁^{3/2−1/L} and a²=m₁^{1/L}. Choosing L>2/ε and a large gives the
theorem. ∎

## Theorem 14 (one vertex over a sparse Turán number)
Let 0<γ ≤ 1/2, and let G be a graph with a vertex z such that ex(n,G−z) ≤ c·n^{1+γ} for all n ≥ 1 (c ≥ 1). Put
θ=1/(2−2γ), so 1/2<θ ≤ 1. Constants below depend only on G, c, γ (and A).

(a) R(G,H)=O(m^{1/2+θ}) for every H.
(b) If R(G,K_n) ≤ An² for all n, then R(G,H)=O(m^{3/4+θ/2}·log m) for every H with m ≥ 2.

In particular, if G is a subgraph of the wheel K₁+C_{2k}, k ≥ 2, then ex(n,C_{2k})=O(n^{1+1/k}) (Bondy–Simonovits, J. Combin.
Theory Ser. B 16 (1974) 97–105) allows γ=1/k. The exponents become 1+1/(2(k−1)) in (a) and 1+1/(4(k−1)) in (b),
and the latter tends to 1 as k→∞. (K4* is the wheel K₁+C₄ minus a spoke; for it Theorems 9 and 12 are better.)

**Proof.** Let Γ be G-free on N ≥ 64m vertices, and let x have maximum degree D. *If D ≥ C₁m^θ, then H embeds.*
Γ[N(x)] is (G−z)-free, so its average degree is at most 2cD^γ. By Markov there is U⊆N(x) with |U| ≥ 3D/4 and
Δ(Γ[U]) ≤ T:=8cD^γ. Then (T+1)² ≤ 81c²D^{2γ} ≤ 3D²/(32m) if C₁ is large, because D^{2−2γ} ≥ C₁^{2−2γ}m. Let B be the set
of vertices of H of degree more than N/(4D); |B| ≤ 8mD/N ≤ D/8. Exactly as in the claim of Lemma 8, with
k₀=⌊3D/(4(T+1))⌋ ≥ 1, B embeds in U: the first min(|B|,k₀) vertices in decreasing degree order go to an independent
set, and for each later vertex at most (2m/k₀)T+|B| ≤ 16m(T+1)²/(3D)+D/8 ≤ 5D/8<|U| vertices of U are blocked. For
the remaining vertices at most (N/(4D))D+2m<N vertices of Γ are blocked. So H embeds.

Hence assume Δ(Γ)<D₁:=C₁m^θ.

(a) Let N=⌈Cm^{1/2+θ}⌉ with C large (then N ≥ 64m as θ>1/2). Turán gives an independent set of size ≥ N/(D₁+1) ≥ ⌈√m⌉.
Put the ⌈√m⌉ vertices of largest degree there. The others have degree ≤ 2√m, and at most 2√m·D₁+2m<N vertices are
blocked.

(b) Let N=⌈Cm^{3/4+θ/2}ln m⌉ and let m be large. As 3/4+θ/2>1, N exceeds any fixed multiple of m·ln⁴m. Now repeat
the proof of Theorem 12 with Γ'=Γ, N'=N and this D₁. It uses no property of G except the clique hypothesis and
Δ(Γ)<D₁, and it needs only |U| ≥ N/(510A√m ln²N), |U| ≥ 2⌈√m⌉ and |B| ≤ 16mD₁/N ≤ |U|/4. The last condition is
N² ≥ 32640·A·C₁·m^{3/2+θ}ln²N, which holds for C large. The second holds since N/(√m ln²N) is at least
m^{1/2+c'} for some c'>0 depending on γ and all large m. ∎

## What remains after Part II
Even for G=K4* the implication is open. By Lemma 10 and Theorem 12, for N=Cm the undecided hosts have (up to
logarithms) √m ≪ Δ(Γ) ≪ m^{2/3}. It is not known whether R(K4*,K_n)=O(n²); if this is false, 568 holds trivially for K4*.
Novelty: these statements were compared only with `research.md` and `prior_art.md`, offline. The K_n case of
Theorem 9(a) is Bradač–Gishboliner–Sudakov's R(K4*,K_n)=O(n^{5/2}), and Lemma 11 is standard.

`check3.py` tests Lemma 7, the choice of x in Lemma 10, the counting bound in Lemma 11 and the combinatorial step (2) of
Theorem 13 on small cases. These are sanity checks; no proof depends on them.

# Part III (2026-12-24)

## Theorem 15. Logarithmic saving for clique targets

For integers \(t\ge 3\),
\[
R(K_4^*,K_t)=O\!\left(\frac{t^{5/2}}{(\log t)^{5/2}}\right).
\]

**Sparse-neighborhood estimate.** If every neighborhood of a graph \(F\) is \(C_4\)-free, \(F\) has \(s\) vertices, and \(\Delta(F)\le D\), then
\[
\alpha(F)\ge c s\,\frac{\log(2+D)}{1+D}.
\tag{3}
\]
Here and below \(c>0\) denotes an absolute constant that can change between appearances. By the \(C_4\) extremal bound, every neighborhood spans \(O(D^{3/2})\) edges. Apply the [Alon–Krivelevich–Sudakov sparse-neighborhood coloring theorem](https://people.math.ethz.ch/~sudakovb/sparse.pdf) with \(f\) a sufficiently small constant times \(\sqrt D\) for large \(D\). Greedy coloring covers bounded \(D\). The same lower bound holds with \(D\) replaced by the average degree \(d\) and a smaller absolute constant, since at least half the vertices have degree at most \(2d\). Every induced subgraph retains the neighborhood condition.

**Proof.** Follow the diamond count in [Bradač–Gishboliner–Sudakov, Section 6](https://people.math.ethz.ch/~sudakovb/ramsey-size-linear-graphs.pdf#page=17). Let \(F\) be \(K_4^*\)-free on \(N=\lceil C t^{5/2}/(\log t)^{5/2}\rceil\) vertices with \(\alpha(F)<t\). Its neighborhoods are \(C_4\)-free because a 4-cycle with a common apex contains \(K_4^*\).

For any induced subgraph on \(s\) vertices of average degree \(d_s\), (3) and Turán's bound give \(d_s+1\ge c(s/t)\log(2+s/t)\). For large \(t\), this implies \(d(F)\ge c (N/t)\log t\). Prune vertices of current degree below \(d(F)/4\) to obtain \(W\) of minimum degree at least \(d(F)/4\) and at least \(Nd(F)/4\) edges. On each link \(L=W[N_W(x)]\), the same bound gives \(d(L)\ge c(N/t^2)(\log t)^2\), since \(s/t\ge c(N/t^2)\log t\) grows polynomially in \(t\).

Write \(\delta_W(x)=|N_W(x)|\). Summing over links counts ordered spines \(xy\) and unordered tip pairs of diamonds. Jensen's inequality gives
\[
\sum_{x\in W}\sum_{y\in N_W(x)}\binom{\deg_{W[N_W(x)]}(y)}{2}
\ge c\sum_{x\in W}\delta_W(x)\left(\frac{N(\log t)^2}{t^2}\right)^2
\ge c\,\frac{N^4(\log t)^5}{t^5}.
\]
By Lemma 7 a pair of tips determines its spine, so the same sum is at most \(2\binom{N}{2}\). Taking \(C\) sufficiently large contradicts this inequality. ∎

## Theorem 16. Uniform square-root independence alone cannot imply size-linearity

For every \(\varepsilon>0\) there is a constant \(c_\varepsilon>0\) and, for arbitrarily large \(m\), there are a graph \(H\) with at most \(m\) edges and no isolated vertices and a graph \(\Gamma\) on at least \(m^{3/2-\varepsilon}\) vertices such that
\[
\alpha(\Gamma[S])\ge c_\varepsilon\sqrt{|S|}
\quad\text{for every nonempty } S\subseteq V(\Gamma),
\qquad H\not\subseteq \overline\Gamma.
\]
This strengthens Theorem 13 by making the coefficient independent of \(m\). The construction addresses the hereditary independence property used in #568.

**Proof.** Fix an integer \(L\ge3\) with \(1/L<\varepsilon\). Let \(a\) be a large integer, \(m_0=a^{2L}\), \(N=a^{3L-2}\), and \(b=\lfloor\log_2\sqrt N\rfloor\). Independently assign each host vertex a uniform label in \([2^k]\) at each scale \(k=1,\ldots,b\). Include \(k=0\) with a single label. For distinct vertices let \(k(u,v)\) be the largest scale where the labels agree. Write \(w(k)=\log_a 2^k\).

For any set \(Y\subseteq[ b]\), the cell consisting of vertices with prescribed labels at all \(k\in Y\) has expected size \(N/\prod_{k\in Y}2^k\). With probability tending to one, all cells with \(|Y|\le L\) have size at most
\[
C_L\max\!\left(Na^{-\sum_{k\in Y}w(k)},\log N\right).
\tag{4}
\]
Indeed the number of such cells is at most \((L+1)(b+1)^L N^{L/2}\). For a fixed cell, with binomial mean \(\mu\), the tail at a threshold \(r\ge C_L\max(\mu,\log N)\) is at most \((e\mu/r)^r\). Taking \(C_L>24(3L-2)\) makes the union bound tend to zero. Fix labels satisfying this bound.

Use the same parts \(P_i\), \(1\le i\le L\), and edge probabilities as in Theorem 13. Thus \(|P_i|=a^{2L-i}\), and a pair across parts \(i,j\) is an \(H\)-edge with probability \(a^{i+j-2L}\), also valid within a part. Fix \(\eta=1/(4L^2)\). For a map of the parts \(i\le j\), call a pair low if \(w(k(f(p),f(q)))<i-1/3\). With probability tending to one, \(H\) has at most \(2L^2m_0\) edges and every injection of a pair of parts with at least an \(\eta\)-fraction of low pairs maps at least \(\eta m_0/8\) edges to low pairs. The latter follows by a Chernoff bound for each injection, where the mean is at least \(\eta m_0/3\), then a union bound over \(N^{2a^{2L-i}}\) injections for each \(i,j\). Fix such an \(H\).

Independently include each red edge \(uv\) with probability \(\tfrac12 a^{-1/6} 2^{-k(u,v)}\). For a low pair from parts \(i,j\), this probability exceeds \(\tfrac12 a^{-i+1/6}\). The probability that a fixed injection with an \(\eta\)-fraction of low pairs sends all its \(H\)-edges to blue is at most \(\exp(-\eta a^{2L-i+1/6}/16)\). Summing again over the injections shows that any blue embedding must have fewer than an \(\eta\)-fraction of low pairs for each \(i,j\), with probability tending to one.

The square-root bound holds simultaneously. For any single scale \(k\) and any \(r\)-subset of one of its cells with \(1\le r\le 2^{k+1}\), the expected number of red edges in the subset is at most \(r a^{-1/6}\). The probability of \(C_L r\) or more edges is at most \((e a^{-1/6}/C_L)^{C_L r}\). Choose \(C_L>24(3L-2)\). For sufficiently large \(a\) this is at most \(N^{-3r}\). There are at most \((b+1)N^r\) choices of \(k\) and the subset for each \(r\), since any given nonempty subset belongs to at most one cell at each scale. The union bound tends to zero. For nonempty \(S\), set \(k=\lfloor\log_2\sqrt{|S|}\rfloor\) and \(r=\lceil\sqrt{|S|}\rceil\). Some cell has at least \(r\) vertices in \(S\) because \(|S|/2^k\ge\sqrt{|S|}\), and \(r\le2^{k+1}\). Turán on \(r\) such vertices gives at least \(r/(2C_L+1)\) independent vertices. Fix a red graph satisfying this and the previous embedding restriction.

Suppose a blue embedding exists. Sample two independent uniform vertices \(u_i,u_i'\) from each \(P_i\). With probability at least \(1/2\) all cross scales \(k_{ij}=k(f(u_i),f(u_j))\) for \(i<j\) and diagonal scales \(k_{ii}=k(f(u_i),f(u_i'))\) satisfy \(w(k_{ij})\ge\min(i,j)-1/3\), with the diagonal pairs distinct. This follows from the low-pair restriction and a union bound. Make \(k_{ji}=k_{ij}\). Some specific pattern occurs with probability at least \(1/[2(b+1)^{L^2}]\). Write \(Y_i=\{k_{ij}:1\le j\le L\}\). Conditioning on all choices except \(u_i\), there are fixed choices such that at least \(|P_i|/[2(b+1)^{L^2}]\) images of \(P_i\) lie in one cell for \(Y_i\). By (4) and \(|P_i|\ge a^L\),
\[
\sum_{k\in Y_i}w(k)\le L-2+i+O_L\!\left(\frac{\log\log a}{\log a}\right).
\tag{5}
\]
Let \(i\) be the first row containing an index of weight at least \(L-1/3\). Such a row exists because of \(k_{LL}\). If \(i=1\), (5) contradicts the weight \(L-1/3\). If \(i>1\), the index \(k_{i-1,i}\) is different from that index since it also belongs to row \(i-1\), and it has weight at least \(i-1-1/3\). The two weights sum to at least \(L+i-5/3\), again contradicting (5) for sufficiently large \(a\).

Finally delete any isolated vertices of \(H\). Any embedding of what remains extends to all of \(H\) because \(v(H)\le N\), so the obstruction survives. For \(m=\lceil2L^2m_0\rceil\) and large \(a\), \(N=a^{3L-2}\ge m^{3/2-\varepsilon}\). ∎

## Theorem 17. Logarithmic savings for arbitrary targets

For \(m\ge3\) and every \(m\)-edge \(H\) without isolated vertices,
\[
R(K_4^*,H)=O\!\left(\frac{m^{5/4}}{(\log m)^{3/4}}\right).
\]
If \(R(K_4^*,K_t)\le At^2\) for all \(t\), then
\[
R(K_4^*,H)=O_A\!\left(m^{13/12}(\log m)^{3/4}\right).
\]

**Embedding into a sparse set.** Put \(L=\log m\), \(j=\lceil\sqrt{mL}\rceil\) and \(\beta=b_0\sqrt{L/m}\), where \(b_0>0\) is a sufficiently small absolute constant. If a \(K_4^*\)-free host has a set \(U\) with \(|U|\ge m^{0.55}\) and \(\Delta(\Gamma[U])\le\beta |U|\), then \(\alpha(\Gamma[U])\ge j\) for large \(m\). In (3) take \(D=\beta|U|\); for large \(m\), \(\log(2+D)\ge 0.04 L\) and \(D+1\le2D\). Embed any set \(B\subseteq V(H)\) of size at most \(|U|/4\) by placing its \(\min(j,|B|)\) highest-degree vertices in an independent set in \(U\). Each later vertex of \(B\) has degree in \(H\) at most \(2m/j\), hence at most \((2m/j)\beta |U|+|U|/4<|U|\) positions are blocked. This embeds \(H[B]\) into \(\overline{\Gamma[U]}\).

**Unconditional bound.** Set \(N=\lceil C m^{5/4}/L^{3/4}\rceil\) and apply Lemma 8. Unless \(H\) already embeds, an induced \(U\) has \(|U|\ge N/2\) and maximum degree below \(24(mN)^{1/3}\). The latter is at most \(\beta |U|\) if \(C\) is sufficiently large, since \(N^{2/3}\ge C^{2/3}m^{5/6}/\sqrt L\). Take \(B=V(H)\) in the sparse-set embedding.

**Conditional degree reduction.** Assume the clique hypothesis with \(A\ge1\). For \(N\ge512m\), unless \(H\) embeds, Lemma 8 supplies an induced host on at least \(N/2\) vertices of maximum degree below \(24(mN)^{1/3}\). Let \(D_*\) be the least power of two at least \(K A^{1/3}m^{2/3}\), with \(K=2^{21}\). At dyadic thresholds \(D\) down to \(D_*\), the current host has maximum degree below \(2D\). Delete its vertices \(X\) of degree at least \(D\) if \(|X|<ND_* /(32D)\). The total deleted over thresholds is at most \(N/16\). Pick the largest threshold as the largest power of two at most \(24(mN)^{1/3}\). If this is below \(D_*\), the reduction already holds.

If a threshold instead has \(|X|\ge ND_* /(32D)\), the host has at least \(ND_* /64\) edges. Pruning vertices of current degree below \(D_* /128\) leaves a nonempty induced \(W\) of minimum degree at least \(D_* /128\). Use the choice of \(x\) in Lemma 10 on \(W\). This gives \(\delta=|N_W(x)|\ge D_* /128\), \(s\) vertices of codegree two with \(x\), and a set \(U\subset N_W(x)\) of size at least \(3\delta/4\) and maximum degree at most \(T=\sqrt{16s/\delta+4}\).

Let \(B\) consist of the vertices of \(H\) of degree above \(N/(16D)\), so \(|B|\le32mD/N\). Since \(D\le24(mN)^{1/3}\), this is at most \(768m^{2/3}(m/N)^{2/3}\le\delta/8\). Also \(\delta\ge12A^{1/3}m^{2/3}\). The two cases of Lemma 10 embed \(B\) inside \(W\), using just these bounds on \(|B|\) and \(\delta\). To finish the embedding, use the current host before pruning to \(W\). Each remaining vertex of \(H\) has at most \((N/(16D))2D+2m=N/8+2m<7N/16\) blocked positions, and the host has at least \(7N/16\) vertices. Thus if \(H\) fails to embed, the degree reduction ends with an induced host \(\Gamma'\) on \(N'\ge 7N/16\) vertices of maximum degree below \(D_*\).

**Conditional embedding.** Set \(N=\lceil C_A m^{13/12}L^{3/4}\rceil\), and assume \(H\) fails to embed. In Lemma 11 applied to \(\Gamma'\), use \(\beta=b_0\sqrt{L/m}\), \(q=\lceil\beta^{-1}\log N'\rceil+1\) and \(k=\lceil q\log N'\rceil\). The hypotheses hold for large \(m\), since \(6Ak^2=O_A(mL^3)=o(N')\) and every \(Ak^2\)-set contains an independent \(k\)-set. The resulting \(U\) has \(\Delta(\Gamma'[U])<\beta|U|\) and
\[
|U|\ge\frac{N'}{30Ak}\ge c_A\frac{N}{\sqrt m L^{3/2}}\ge m^{0.55}.
\]
Take \(B\) to consist of vertices of \(H\) of degree above \(N'/(8D_*)\). Then \(|B|\le16mD_*/N'\le |U|/4\) for large enough \(C_A\) because \(N^2\ge C_A^2 m^{13/6}L^{3/2}\). The sparse-set embedding handles \(B\). The other vertices of \(H\) can be embedded in the complement of \(\Gamma'\) with at most \(N'/8+2m<N'\) positions blocked at each step. This gives the contradiction. The constants in both bounds may be increased to cover bounded \(m\). ∎

## Theorem 18. An obstruction with maximum degree \(m^{2/3}\)

For every \(1/2<\gamma\le3/2\) and \(\varepsilon>0\) there is a \(c_{\gamma,\varepsilon}>0\) such that, for arbitrarily large \(m\), there are graphs \(\Gamma,H\) with
\[
v(\Gamma)\ge m^{3/4+\gamma/2-\varepsilon}, \qquad
\Delta(\Gamma)\le m^\gamma,\qquad
\alpha(\Gamma[S])\ge c_{\gamma,\varepsilon}\sqrt{|S|}
\quad\text{for every nonempty }S,
\]
where \(H\) has at most \(m\) edges, no isolated vertices, and no copy in \(\overline\Gamma\). At \(\gamma=2/3\), the exponent is \(13/12-\varepsilon\), so the two host properties available after the conditional degree reduction of Theorem 17 cannot on their own yield a smaller power of \(m\).

**Proof.** Choose \(0<\delta<\gamma/2-1/4\) with \(1+\delta>3/4+\gamma/2-\varepsilon\). Take a sufficiently large fixed integer \(L\), and define
\[
i_0=\max\!\left(1,\left\lceil 2(1+\delta-\gamma)L+1\right\rceil\right),\qquad
m_0=a^{2L},\qquad N=\left\lfloor a^{(2+2\delta)L}\right\rfloor .
\]
Here \(a\) tends to infinity through integers. Choose \(L\) so that \(i_0<L\), \(i_0+2\delta L<L-1/3\), and \(2\delta L<L-5/3\). The inequalities \(2(1+\delta-\gamma)+2\delta<1\) and \(2\delta<1\) ensure that all three can be satisfied.

Use the labels, scale weights and cell bound (4) of Theorem 16 with this \(N\). Define \(H\) by the same independent edge probabilities on the parts \(P_i\) with \(i_0\le i\le L\). The same union bound gives \(e(H)\le2L^2m_0\) and at least \(\eta m_0/8\) low images of edges for each injection with at least an \(\eta\)-fraction of low pairs, where \(\eta=1/(4L^2)\) and the low threshold for parts \(i\le j\) is still \(i-1/3\). This count uses \(\mu\ge\eta m_0/3\) for each such injection and \(\log(N^{2|P_i|})=O_L(a^{2L-i}\log a)\).

Include red edges independently with the capped probabilities
\[
\min\left\{\frac{m_0^\gamma}{4N},\ \tfrac12 a^{-1/6}2^{-k(u,v)}\right\}.
\]
Capping only decreases red edge counts, so the cell-subset sparsity argument of Theorem 16 still gives the square-root bound with probability tending to one. Each vertex has expected red degree at most \(m_0^\gamma/4\), giving \(\Delta(\Gamma)\le m_0^\gamma\) with probability tending to one by a Chernoff bound and the union bound over all vertices. Finally, the cap is at least \(\tfrac12 a^{-i+1/6}\) for all \(i\ge i_0\) and sufficiently large \(a\), since it is at least \(\tfrac14 a^{-2(1+\delta-\gamma)L}\). Thus each low pair receives an edge with probability at least \(\tfrac12 a^{-i+1/6}\). The same union bound shows that every blue embedding has fewer than an \(\eta\)-fraction of low pairs in each pair of parts.

If a blue embedding exists, the sampling and conditioning in Theorem 16 give sets \(Y_i\) of shared scale indices satisfying \(w(k_{ij})\ge \min(i,j)-1/3\) and
\[
\sum_{k\in Y_i}w(k)\le 2\delta L+i+O_L\!\left(\frac{\log\log a}{\log a}\right).
\]
The only change in the right-hand side comes from \(N/|P_i|\le a^{2\delta L+i}\). Let \(i\) be the first row containing a weight at least \(L-1/3\), which exists by \(k_{LL}\). For \(i=i_0\), the upper bound contradicts \(i_0+2\delta L<L-1/3\). Otherwise \(k_{i-1,i}\) supplies a distinct weight of at least \(i-1-1/3\), so the sum is at least \(L+i-5/3>2\delta L+i\), with fixed slack. This is impossible for large \(a\).

Removing isolated vertices again preserves the obstruction. With \(m=\lceil2L^2 m_0\rceil\), the asserted bounds follow. ∎

**Matching power in the upper bound.** Fix \(c>0\) and \(\gamma>1/2\). A host on \(N=\lceil C_{c,\gamma}m^{3/4+\gamma/2}\log m\rceil\) vertices with \(\Delta(\Gamma)\le m^\gamma\) and \(\alpha(\Gamma[S])\ge c\sqrt{|S|}\) for all \(S\) has every \(m\)-edge target without isolates in its complement. In Lemma 11 use \(A=\max(1,\lceil c^{-2}\rceil)\), \(\beta=1/(16\sqrt m)\) and \(k=\lceil q\log N\rceil\). This gives a set \(U\) of size \(\Omega_c(N/(\sqrt m\log^2 m))\) and maximum degree below \(\beta |U|\). The high-degree set cut at \(N/(8m^\gamma)\) has at most \(16m^{1+\gamma}/N\) vertices, at most \(|U|/4\) for large \(C_{c,\gamma}\). The independent and greedy placements in the proof of Theorem 12 apply with \(D_1=m^\gamma\). In particular, \(N\) exceeds \(6Ak^2\) and \(|U|\) exceeds \(2\lceil\sqrt m\rceil\) for large \(m\), since \(\gamma>1/2\).

**Neighborhood edge bounds.** For \(1/2<\gamma<3/4\) the obstruction can additionally satisfy \(e(\Gamma[X])\le C_\gamma |X|^{3/2}\) for every set \(X\) of size at most \(m_0^\gamma\), including every induced neighborhood of \(\Gamma\) and each of its induced subgraphs. Choose \(\delta\) close enough to \(\gamma/2-1/4\) that \(\tau=1+\delta-3\gamma/2>0\). For \(|X|=s\le m_0^\gamma\), the cap gives expected edge count \(O(s^{3/2}m_0^{-\tau})\). Taking \(C_\gamma\) sufficiently large depending on \(\tau\), the binomial upper tail at \(C_\gamma s^{3/2}\) is at most \(N^{-3s}\) for all large \(a\). Sum over sets to obtain the assertion simultaneously with the earlier properties. At \(\gamma=2/3\) this also rules out improving the power \(13/12\) using only the degree cap, the square-root condition and the numerical neighborhood edge bound in (3).

# Part IV (2026-12-24)

## Theorem 19. A dense link can have a tip pool with near-square-root independence

There are \(K_4^*\)-free graphs \(\Gamma\) with a vertex \(x\) of degree \(D\) whose link \(L=\Gamma[N(x)]\) is \(r\)-regular and bipartite of girth at least six. The canonical tip pool
\[
Y_x=\{y\notin N(x)\cup\{x\}:N(y)\cap N(x)=\{u,v\}\text{ for some }uv\in E(L)\}
\]
has size \(s=Dr^2/2\), every edge of \(L\) supports \(r\) tips in this pool, and
\[
\alpha(\Gamma[Y_x])=O(\sqrt{s}\log^2 s),
\qquad
\max\{|Z|: Z\subseteq Y_x,\ \Gamma[Z]\text{ is triangle-free}\}=O(s/\log s).
\]
Here \(r=q+1\) can be any sufficiently large prime power plus one, and \(D\) can be any positive integer multiple of \(2(q^2+q+1)\). The whole host satisfies \(\alpha(\Gamma[S])\ge c\sqrt{|S|}\) for every nonempty \(S\), with an absolute \(c>0\).

**Construction of the pool.** Take \(L\) to be a disjoint union of incidence graphs of the projective plane of order \(q\), with vertices the points and lines and edges the incidences. Distinct pairs of points lie on one common line, so \(L\) is \(C_4\)-free. For each \(e\in E(L)\), create a fiber \(Y_e\) of \(r\) vertices, and put \(Y=\bigcup_e Y_e\). A pair of vertices in \(Y\) is eligible for an edge of \(Q\) if their fiber labels are vertex-disjoint edges of \(L\). The degree of the graph of ineligible pairs is at most \(2r^2\le3\sqrt{s}\), using \(D\ge r^2\). We seek a diamond-free graph \(Q\) of eligible edges in which no vertex has two neighbors in the same fiber.

Sample each eligible edge independently with probability \(p=1/(\sqrt{s}\log s)\). Put \(k=\lceil32p^{-1}\log s\rceil\) and \(\ell=\lceil s/\log s\rceil\). Use the asymmetric Lovász local lemma in the edge-variable dependency graph, in the form of [Spencer's triangle Ramsey argument](https://cs.nyu.edu/~spencer/papers/french.pdf). The bad events and their assigned local-lemma weights are as follows.

| Event | Probability upper bound | Weight |
| --- | --- | --- |
| Two eligible edges from one vertex into a fiber both appear | \(p^2\) | \(2p^2\) |
| The five edges of an eligible diamond all appear | \(p^5\) | \(2p^5\) |
| A specified \(k\)-set is independent | \(\exp(-p k^2/4)\) | \(\exp(-p k^2/8)\) |
| A specified \(\ell\)-set induces no triangle | \(\exp(-\ell^3p^3/20)\) | \(\exp(-\ell^3p^3/40)\) |

The \(k\)-set contains at least \(k^2/4\) eligible pairs for large \(s\), because each vertex loses at most \(3\sqrt{s}\) pairs. Each \(\ell\)-set contains at least \(\ell^3/10\) eligible triples forming potential triangles, since at most \(O(\ell^2\sqrt{s})=o(\ell^3)\) triples use an ineligible pair. The term for distinct overlapping triangle events in Janson's inequality is \(O(\ell^4p^5)=o(\ell^3p^3)\) since \(\ell p^2=o(1)\). This gives the last probability bound.

For a single eligible edge variable, at most \(2r\) events of the first type and \(O(s^2)\) events of the second type involve it. There are at most \(s^k\) events of the third type and \(s^\ell\) of the fourth type involving it. By the choices of \(k,\ell,p\), the sum of the weights of events involving that variable is at most
\[
M=O(rp^2+s^2p^5)+s^{-3k}+s^{-3\ell}
   =o(\ell p^3)=o(p).
\]
For the penultimate equality, \(r/(\ell p)=o(1)\) and \(s^2p^2/\ell=o(1)\). Each event using \(h\) variables has a neighbor-weight product at least \(\exp(-2hM)\), because all weights are below \(1/2\). For the first two events \(h\le5\) and the product exceeds \(1/2\). For the independent-set event \(h\le k^2/2\) and \(M=o(p)\). For the triangle-free-set event \(h\le\ell^2/2\) and \(M=o(\ell p^3)\). In each case the probability is at most the weight times the product. There is therefore a \(Q\) avoiding all four event types.

**Assembling and checking \(\Gamma\).** Keep the edges of \(L\) and \(Q\), make \(x\) adjacent to every vertex of \(L\), and join all vertices in \(Y_e\) to both ends of \(e\). These are all the edges. Use the spine criterion of Lemma 7: each pair of tips of any red spine must have precisely its two spine vertices as common neighbors.

- For a spine \(xu\), its tips lie in \(N_L(u)\). Any pair has \(u\) as its sole common neighbor in \(L\) by \(C_4\)-freeness. The pair does not form an edge of \(L\) by triangle-freeness, so it has no common neighbor in the pool.
- For a spine \(e=uv\) in \(L\), its tips are \(x\) and \(Y_e\). The pair \(x,y\) for \(y\in Y_e\) has only \(u,v\) in common. Two vertices of \(Y_e\) have no common neighbor in \(Q\) by the first local-lemma condition, and share precisely \(u,v\) in \(L\).
- An edge between \(L\) and the pool has just one common neighbor, the other end of the associated link edge. In particular it cannot have a common neighbor in the pool, since such a neighbor would have a fiber label sharing an endpoint with the edge's pool vertex.
- An edge in \(Q\) has no common neighbor in \(L\) since its fiber labels are disjoint. It has at most one common neighbor in \(Q\) by diamond-freeness.

Thus \(\Gamma\) is \(K_4^*\)-free, and \(Y_x=Y\) has the claimed properties. Every induced diamond-free graph on \(n\) vertices has an independent set of size at least \(c_0\sqrt n\): either use Turán when its maximum degree is at most \(\sqrt n\), or use a maximum-degree neighborhood, which is a matching with possible isolated vertices. Partition \(\Gamma\) into \(L\) and \(Q\cup\{x\}\). Both parts are diamond-free, so applying the independent-set bound to the larger part of \(S\) proves the last assertion. ∎

In particular, one can arrange \(D\) between \(r^{2+\eta}\) and \(r^{4-\eta}\) for any fixed \(0<\eta<1\). Then \(d(x)\) lies polynomially between \(\sqrt{v(\Gamma)}\) and \(v(\Gamma)^{2/3}\), and the link degree \(r\) is polynomially above \(D/\sqrt{v(\Gamma)}\). A method based on a single link in this degree range cannot assume its canonical tip pool has a power improvement over square-root independence or a positive-fraction triangle-free induced subgraph.

## Theorem 20. Embedding a core and its ordered remainder

Let \(H\) have \(m\ge1\) edges and no isolated vertices. Let \(A\subseteq V(H)\) have \(a\) vertices and put \(\rho=R(K_4^*,H[A])\), taking \(\rho=1\) if \(A\) is empty. Let \(M=m-e(H[A])\) count the edges with at least one endpoint outside \(A\). Fix an order of \(V(H)\setminus A\). At each vertex in that order, suppose the number of neighbors in \(A\) or earlier in the order is at most \(b\ge1\), of whom at most \(d\) are earlier vertices outside \(A\). Put \(k=\max\{b,\operatorname{degen}(H[A])\}\). Then, with an absolute hidden constant,
\[
R(K_4^*,H)
 \le \rho+O\!\left(M+b(a+k)+b\,k^{2/3}\rho^{1/3}+d\,b^{3/2}\right).
\tag{6}
\]

**Proof.** Write \(N=\rho+P\), where \(P\) is the ceiling of a sufficiently large constant times the expression inside the \(O(\cdot)\) in (6). Let \(\Gamma\) be a \(K_4^*\)-free graph on \(N\) vertices. Set \(D_*\) to the largest power of two at most \(N/(8b)\), so \(D_*>N/(16b)\). Set
\[
r_0=K\left(a+k+k^{2/3}\rho^{1/3}+d^{2/3}N^{1/3}\right)
\]
for a sufficiently large absolute \(K\). The constant in \(P\) can be chosen so that \(2048br_0+4096M\le P/4\). In fact \(b d^{2/3}N^{1/3}\le b k^{2/3}\rho^{1/3}+(d b^{3/2})^{2/3}P^{1/3}\), by \(d\le k\), and the latter term divided by \(P\) is at most the constant in \(P\) to the power \(-2/3\).

Descend through the dyadic thresholds \(D\) from the largest power of two at most \(N\) down to \(D_*\). At each step the current graph has maximum degree below \(2D\). Write
\[
B_D=\{v\in V(H)\setminus A:\deg_H(v)>N/(16D)\}.
\]
Delete the current host vertices of degree at least \(D\) if their number is less than
\[
\frac{64N(r_0+|B_D|)}{D}.
\tag{7}
\]
Across all thresholds the \(r_0\)-terms sum to at most \(128Nr_0/D_*\le2048br_0\). A target vertex \(v\) contributes to the sum \(\sum_D |B_D|/D\) only for \(D>N/(16\deg_H(v))\), with total contribution at most \(32\deg_H(v)/N\) by a geometric sum. The degree sum outside \(A\) is at most \(2M\), so the \(|B_D|\)-terms sum to at most \(4096M\). The current graph thus always has at least \(N-P/4\ge 3N/4\) vertices and at least \(\rho\) vertices.

If all thresholds make such deletions, the remaining host contains a blue copy of \(H[A]\). Extend in the specified tail order. Each new target vertex has at most \(b\) already embedded neighbors, so at most \(bD_*+a+2M\le N/4\) positions are blocked. Here \(a+2M\) bounds \(v(H)\) and is at most \(N/8\) for the chosen constant in \(P\).

Otherwise let \(D\) be the first threshold where (7) does not permit deletion. Put \(B=B_D\). The current graph has at least \(32N(r_0+|B|)\) edges, so pruning vertices of current degree below \(r_0+16|B|\) leaves a nonempty induced graph \(W\). By Lemma 7 and its use in Lemma 10 there exists \(x\) with \(\delta=|N_W(x)|\), \(s\) vertices of codegree exactly two with \(x\) in \(W\), and \(U\subseteq N_W(x)\) of size at least \(3\delta/4\) and maximum red degree at most \(T=(16s/\delta+4)^{1/2}\). Here \(\delta\ge r_0+16|B|\). The choice of \(x\) uses the sum inequality in Lemma 7 to ensure that \(\sum_{y\in N_W(x)}\binom{\operatorname{codeg}_W(x,y)}2\le s\), and then trims the link vertices above the stated degree threshold.

If \(s>4\delta\) and \(s\ge 4\rho/3\), discard \(N_W(x)\) from the codegree-two set. At least \(3s/4\ge\rho\) vertices remain, and in their complement we embed \(H[A]\). Every image used has exactly two red neighbors in \(N_W(x)\). Embed \(B\) in \(U\) in the specified tail order, restricted to \(B\). At each step at most \(2b+dT+|B|\) positions are blocked. This is less than \(3\delta/4\) because \(|B|\le\delta/16\), \(T\le\sqrt{20N/\delta}\), and the choice of \(r_0\) guarantees \(\delta\ge16b\) and \(\delta^{3/2}\ge 8\sqrt{20}\,d\sqrt N\) when \(K\) is large.

In the other case \(T+1=O(1+\sqrt{\rho/\delta})\). Embed \(A\) in \(U\) in a degeneracy order, then embed \(B\) in \(U\) in its restricted tail order. At each step at most \(kT+a+|B|\) positions are blocked. The terms \(a+k\) and \(k^{2/3}\rho^{1/3}\) in \(r_0\) give \(a+k(T+1)\le\delta/2\) for large \(K\), so the greedy placement succeeds.

Finish by embedding all remaining target vertices into the current host before pruning to \(W\), in arbitrary order. They have total degree at most \(N/(16D)\), and the current red maximum degree is below \(2D\), so at most \(N/8+a+2M\le N/4\) positions are blocked. ∎

**Consequences.**

1. For every \(d\)-degenerate \(H\), take \(A=\varnothing\) and \(b=d\), yielding the unconditional bound \(O(m+d^{5/2})\). In particular \(K_4^*\) is Ramsey size-linear on targets of degeneracy \(O(m^{2/5})\).
2. If \(A\) is a vertex cover, take \(d=0\) and \(b\le a\). With \(\rho(a)=R(K_4^*,K_a)\) this proves \(R(K_4^*,H)=O(m+\rho(a)+a^{5/3}\rho(a)^{1/3})\). Under the quadratic clique hypothesis this is linear on targets with cover number \(O(m^{3/7})\). Unconditionally, Theorem 15 gives the linear range \(a=O(m^{2/5}(\log(2m))^{1/3})\). For the complete split target \(K_a\vee\overline{K_t}\), the latter condition includes \(t\ge a^{3/2}/(\log(2a))^{5/6}\) up to constant factors. Under the quadratic hypothesis it includes \(t\ge a^{4/3}\).
3. Under the quadratic clique hypothesis, the bound is linear if \(a=O(\sqrt m)\) and \(b=O(m^{1/3})\), with no restriction on the edges inside the core \(A\). More generally, if \(\rho=O(m)\), \(b=O(m^{1/3})\), and \(a=O(m^{2/3})\), (6) is linear, since \(\operatorname{degen}(H[A])\le\sqrt{2m}\) and \(d\le b\). This applies unconditionally when the \(\lceil m^{1/3}\rceil\)-core of \(H\) is bipartite, using the bipartite-target theorem of [Bradač, Gishboliner and Sudakov](https://arxiv.org/abs/2202.10388) for that core and reversing the order of its discarded vertices.

# Part V (2026-12-24)

## Theorem 21. A packing improvement for maximum-degree targets

Let \(H\) have \(m\ge1\) edges, no isolated vertices, and maximum degree at most \(g\). Then
\[
R(K_4^*,H)=O\!\left(m+\frac{g^{5/2}}{\log(2+g)}\right).
\tag{8}
\]
In particular the linear range for maximum degree extends to \(g=O((m\log(2m))^{2/5})\).

**Packing input.** Use Theorem 1.3 of [Kang, Kim and Zhang](https://arxiv.org/abs/2612.33206). Two graphs on \(u\) vertices of maximum degrees \(a,b\ge 1\) pack if one graph has bipartite neighborhoods and \(ab\le c u\max(1,\log\min(a,b))\) for an absolute \(c>0\), which may be reduced. For a \(C_4\)-free graph every neighborhood induces a matching with possible isolated vertices. In fact, two incident edges in a neighborhood, together with the vertex of that neighborhood, would give a \(C_4\). Thus the packing theorem applies to the red graph of any link in a \(K_4^*\)-free graph.

**Proof of (8).** Bounded \(g\) follows from Theorem 20, so let \(g\) be sufficiently large. Put \(L=\log(2+g)\) and \(N=\lceil C(m+g^{5/2}/L)\rceil\) for a sufficiently large absolute \(C\). Put \(r=K(g+(g^2N/L^2)^{1/3})\) with an absolute \(K\) to be chosen first. Run the dyadic procedure from Theorem 20 with \(D_*\) the largest power of two at most \(N/(8g)\), and \(B_D=\{v:\deg_H(v)>N/(16D)\}\). At threshold \(D\), delete the vertices of red degree at least \(D\) if their number is below \(64N(r+|B_D|)/D\). The total deletions are at most \(2048gr+4096m\le N/4\), by the degree costs in Theorem 20 and the choice \(N\ge C g^{5/2}/L\). Indeed \(g^2/N=O(1/C)\) and \(g^{5/3}N^{1/3}/(L^{2/3}N)\le C^{-2/3}\). If all thresholds make deletions, greedily embed into the remaining host of maximum red degree below \(D_*\).

Otherwise, put \(B=B_D\) at the first threshold where deletion is skipped. As in Theorem 20, the current graph has an induced nonempty \(W\) of minimum degree at least \(r+16|B|\). The diamond count supplies a root \(x\) with degree \(\delta\) in \(W\) and a subset \(U\subseteq N_W(x)\) of size \(u\ge3\delta/4\) whose maximum red degree is at most \(T=\sqrt{20N/\delta}\). Here the bound follows from \(s\le N\) in \(\sqrt{16s/\delta+4}\), and \(\delta\le N\). We can pack \(H[B]\) into the complement of the \(C_4\)-free red graph on \(U\), padding \(H[B]\) with isolated vertices.

To see the packing condition, write \(a=\Delta(H[B])\le g\) and \(b=\Delta(\Gamma[U])\le T\). The case where either graph has no edges is immediate. If \(ab\le cu\), the theorem applies. Otherwise \(b>cu/g\ge 3c\delta/(4g)\), and \(a>cu/T\ge 3c\delta^{3/2}/(4\sqrt{20N})\). The inequalities \(N\ge C g^{5/2}/L\) and \(\delta\ge K(g^2N/L^2)^{1/3}\) give \(b\ge c_1\sqrt g/L\) and \(a\ge c_2 g/L\), where \(c_1,c_2>0\) are independent of \(g\). For sufficiently large \(g\), \(\log\min(a,b)\ge (\log g)/3\). Also \(ab\le g T\le \sqrt{20}K^{-3/2}\delta L\). Choose \(K\) large enough for this to be at most \(c u(\log g)/3\) for all sufficiently large \(g\). This gives the packing. Finally embed the remaining target vertices into the current host before pruning to \(W\), using their degree bound \(N/(16D)\), the red degree bound \(2D\), and the available \(3N/4\) host vertices. ∎

## Theorem 22. No general extraction of a sparse or diamond-free linear part

There are \(K_4^*\)-free graphs \(\Gamma\) on arbitrarily large \(N\) such that for every fixed \(\eta>0\) and sufficiently large \(N\), every set of at least \(\eta N\) vertices has average red degree \(\Omega_\eta(N^{49/80})\) and contains a diamond. The whole red graph has maximum degree \(O(N^{49/80})\). Nevertheless its complement contains every graph without isolated vertices and with at most \(cN\) edges for an absolute \(c>0\).

**Proof.** Let \(q\) tend to infinity through integers and put \(p=q^{-11/20}\). We use two graphs on \(q\) vertices obtained by alteration.

- There is a triangle-free graph \(F\) with maximum degree \(O(qp)\) in which every set of size at least \(\eta q\), for each fixed \(\eta>0\) and large \(q\), spans \(\Omega_\eta(q^2p)\) edges. Start with \(G(q,p)\). Every \(\lceil q/\log q\rceil\)-set has at least half its expected edges with probability tending to one, by the Chernoff bound and union bound, since \(q^2p/\log^2 q\gg q\). Averaging over such subsets gives the same relative lower density for larger sets. The maximum degree bound holds by a Chernoff bound. The expected total triangle count is \(O(q^3p^3)=O(q^{27/20})\), so with probability tending to one it is at most \(q^{7/5}\). Remove one edge from each triangle. This changes at most \(q^{7/5}=o(q^2p/\log^2 q)\) edges.
- There is a graph \(Q\) with no \(K_4^*\) in which every \(\lceil q/\log q\rceil\)-set contains a diamond. Start with a separate \(G(q,p)\). For \(\ell=\lceil q/\log q\rceil\), the mean number of diamonds in an \(\ell\)-set is \(\mu=\Theta(\ell^4 p^5)\). In Janson's lower-tail inequality the terms for overlapping distinct diamonds are \(O(\ell^6p^9+\ell^5p^8+\ell^5p^7+\ell^4p^6)=o(\mu)\). For overlaps in one, two, three or four edges the union uses at most six, five, five or four vertices, respectively. Thus fewer than half the mean occurs with probability \(\exp(-\Omega(\mu))\), and \(\mu\gg q\) gives the property of having at least \(\mu/2\) diamonds simultaneously in all \(\ell\)-sets. The global maximum pair codegree is at most an absolute constant with high probability, since each codegree has mean at most \(q^{-1/10}\) and a union bound over \(q^2\) pairs applies. Each edge then belongs to \(O(1)\) diamonds, by counting the triangles that contain that edge and a second triangle on an edge of the first. The expected total number of copies of \(K_4^*\) is \(O(q^5p^7)=O(q^{23/20})\). With probability tending to one there are at most \(q^{6/5}\) copies. Deleting one edge from each destroys \(O(q^{6/5})=o(\ell^4p^5)\) diamonds and leaves the desired \(Q\).

Blow up each vertex of \(F\) to an independent set of \(q^2\) vertices, using complete red joins for its edges, and call this triangle-free graph \(T\). Its order is \(q^3\), its maximum degree \(D\) is \(\Theta(q^{49/20})\), and every fixed-fraction subset spans \(\Omega_\eta(q^3D)\) edges. For the last assertion, a set of size at least \(\eta q^3\) has at least \(\eta q/2\) clusters occupied by at least \(\eta q^2/2\) vertices, and one can count the joins across the edges of \(F\) on those clusters.

Replace each vertex of \(T\) by a \(q\)-vertex copy of \(Q\). Across each edge of \(T\) put an independently sampled uniform perfect matching between the two copies. There are no other red edges. The resulting graph \(\Gamma\) is \(K_4^*\)-free. Every triangle lies within a single copy because \(T\) is triangle-free and a vertex has at most one neighbor in any other copy. Hence the two triangles of any diamond lie within one copy, and its two tips have no common neighbor outside that copy. The fifth vertex of \(K_4^*\) would have to lie in the copy, which is impossible.

For a fixed set \(S\) of at least \(\eta q^4\) vertices, at least \(\eta q^3/2\) copies have occupancy at least \(\eta q/2\). The edges of \(T\) among those copies give \(\Omega_\eta(q^3D)\) independent matchings. Each matching contributes \(\Omega_\eta(q)\) edges to \(\Gamma[S]\) with probability at least \(1-\exp(-c_\eta q)\), by the hypergeometric Chernoff bound. The probability that at least half fail is \(\exp(-\Omega_\eta(q^4D))\), using independence and a union bound over subsets of the matchings. This permits a union bound over the \(2^{q^4}\) sets \(S\). The conclusion holds for each fixed \(\eta>0\), and one can choose a single sequence using a diagonal choice over \(\eta=1/j\) for positive integers \(j\): for each \(j\), the asserted simultaneous property for the first \(j\) values holds with probability tending to one. Thus \(\Gamma[S]\) has average degree \(\Omega_\eta(D)\). The maximum degree is at most \(D+q-1\). A set of size \(\eta q^4\) has a copy with at least \(\eta q\) of its vertices, and this copy contains a diamond.

Finally the copies indexed by the \(D\) neighbors in \(T\) of a maximum-degree base vertex have no red edges between them. One vertex from each is a red-independent \(D\)-set. For any target with at most \(cN\) edges, place its \(\min(D,v(H))\) highest-degree vertices in that set. Each remaining vertex has degree at most \(2cN/D\). Its already embedded neighbors block at most \((2cN/D)(D+q-1)\le4cN\) positions, and at most \(2cN\) positions are already in use. For \(c<1/6\), greedy extension embeds the target. ∎

## Proposition 23. Triangle obstruction in the unital construction

Let \(q\) run through prime powers. Take the secants of the Hermitian unital in \(\operatorname{PG}(2,q^2)\) as vertices. For each unital point, randomly split its incident secants into two parts by independent fair bits and retain the edges across the split. Then retain each vertex independently with probability \(\pi\). For every fixed \(\varepsilon>0\) and \(q^{-3/2+\varepsilon}\le\pi\le1\), with probability tending to one the resulting graph contains \(K_4^*\). Moreover, making it \(K_4^*\)-free by edge deletion requires \(\Omega(\pi^2 q^7)\) deletions, a positive fraction of its edge count. This covers the sampling scale \(\pi\) of order \(q^{-1}\) in [Mattheus and Verstraëte's \(K_4\)-free construction](https://cris.vub.be/ws/portalfiles/portal/115825623/Mattheus_Verstraete_with_adjustment.pdf).

**Proof.** The unital has \(q^3+1\) points, each secant contains \(q+1\) unital points, and there are \(q^2(q^2-q+1)\) secants. Let the underlying unsplit graph be \(J\). Its maximum degree is \(O(q^3)\), because a secant meets other secants at its \(q+1\) unital points, each on at most \(q^2+1\) projective lines. The maximum codegree in \(J\) is \(O(q^2)\). For two secants \(u,v\), a common neighbor either passes through their intersection (at most \(q^2+1\) lines) or is determined by a pair of distinct unital points, one on \(u\) and one on \(v\) (at most \((q+1)^2\) lines).

A noncollinear triple of unital points determines the three distinct side secants of a triangle in \(J\), with three distinct intersection points. The side triple determines the point triple. There are \(\Theta(q^9)\) such triangles, since at most \(O(q^7)\) point triples are collinear. Each triangle is retained and red with probability \(\pi^3/8\). Indeed the three independent splitting constraints are at distinct points, and the three retained vertices are independent Bernoulli samples.

Let \(X\) count these red triangles in the sampled graph. Two triangle indicators are independent if they have disjoint secant sets, since splitting bits are indexed by point and secant. There are \(O(q^{16})\) ordered pairs sharing exactly one secant, by the bound on the maximum degree, and \(O(q^{11})\) sharing two secants, by the maximum codegree bound. The respective joint probabilities are at most \(\pi^5\) and \(\pi^4\), by vertex retention alone. Thus
\[
\frac{\operatorname{Var}X}{(\mathbb EX)^2}
 =O\!\left(\frac{1}{q^2\pi}+\frac{1}{q^7\pi^2}+\frac{1}{q^9\pi^3}\right)=o(1).
\]
With probability tending to one the sampled red graph therefore has \(\Omega(\pi^3q^9)\) triangles. By Chernoff bounds and a union bound on underlying vertices and pairs, the sample has \(O(\pi q^4)\) vertices, maximum red degree \(O(\pi q^3)\), and maximum pair codegree \(O(\pi q^2)\). The last two statements hold for the sampled unsplit graph as well, since \(q^2\pi\) grows polynomially in \(q\).

For any \(K_4^*\)-free graph \(F\) on \(n\) vertices of maximum degree \(D\), Lemma 7 gives \(\sum_{uv\in E(F)}\binom{\operatorname{codeg}(u,v)}2\le\binom n2\). Cauchy's inequality implies that the number of triangles in \(F\) is \(O(n^2\sqrt{D/n})=O(n^{3/2}\sqrt D)\): if \(T\) counts triangles then \((3T)^2\le e(F)(n^2+3T)\). In the sampled host this permits only \(O(\pi^2 q^{15/2})\) triangles after deletion. Since \(\pi q^{3/2}\to\infty\), this is \(o(X)\). Every deleted edge destroys at most \(O(\pi q^2)\) triangles by the pair-codegree bound. Thus at least \(\Omega(\pi^2 q^7)\) edges must be deleted. The sampled graph has \(O(\pi^2 q^7)\) edges by its maximum degree bound, so the fraction is bounded below. ∎

## Theorem 24. Linear bounds for targets split into two bounded-degeneracy parts

Let \(H\) have \(m\) edges and no isolated vertices. If there is a partition \(A\sqcup B\) of \(V(H)\) with \(H[A]\) and \(H[B]\) both \(d\)-degenerate, then
\[
R(K_4^*,H)=O\!\left((1+d)m\right).
\tag{9}
\]
In particular the bound is linear for each fixed \(d\), without a restriction on the degrees across the partition.

**Closing a set of vertices in a part.** Let \(J\) be \(d\)-degenerate and fix \(P\subseteq V(J)\). Iteratively delete vertices outside \(P\) of current degree at most \(4d\). Let \(X\) be the set left outside \(P\). By degeneracy there are at most \(d(|P|+|X|)\) edges in \(J[P\cup X]\). If \(X\ne\varnothing\), then
\[
(4d+1)|X|\le \sum_{x\in X}\deg_{J[P\cup X]}(x)\le 2d(|P|+|X|),
\]
so \(|X|\le |P|\). Thus the enlarged anchor set \(P\cup X\) has size at most \(2|P|\). In the reverse deletion order every other vertex has at most \(4d\) neighbors in this anchor set or earlier in the order.

**Host preparation.** Theorem 9 covers \(d\ge m^{1/4}\), so suppose \(d<m^{1/4}\). Use the degree regularization of [Bradač, Gishboliner and Sudakov, Lemma 2.2](https://people.math.ethz.ch/~lgishboli/Ramsey_sizelin.pdf). Begin with \(\lceil C(1+d)m\rceil\) vertices, for a large absolute \(C\), and pass to an induced host \(\Gamma\) of order \(N\) at least one sixth as large, average red degree \(D\), and maximum red degree \(\Delta\le D\log N\). The host \(\Gamma\) is \(K_4^*\)-free. We may assume \(\Delta\le C_0m\) for an absolute \(C_0\), since a vertex of degree at least \(C_0m\) has a \(C_4\)-free red link of that order, and \(R(C_4,H)=O(m)\). The latter fact follows either from the size-linearity of \(C_4\) or from the \(O(\sqrt n)\) average degree of a \(C_4\)-free graph on \(n\) vertices and Lemma 2.4 of [BGS](https://people.math.ethz.ch/~sudakovb/ramsey-size-linear-graphs.pdf).

Call an unordered pair poor if its codegree is at most two. Fix an absolute \(\lambda>0\) sufficiently small. We adapt the three cases of the proof of BGS Theorem 3, with the low-average-degree case taking precedence when \(D\le \lambda N\sqrt{\log N/m}\).

**Many poor pairs and high average degree.** If there are at least \(2ND\log N\) poor pairs and \(D>\lambda N\sqrt{\log N/m}\), some \(x\) has at least \(2D\log N\) poor partners \(y\) with \(\deg_\Gamma(y)\le\deg_\Gamma(x)\), by orienting poor pairs towards the endpoint of larger degree. At least \(D\log N\) of these partners lie outside \(N_\Gamma(x)\). Each has at most two red neighbors in \(N_\Gamma(x)\). BGS Lemma 2.1 gives red-anticomplete sets \(X_0\subseteq N_\Gamma(x)\) and \(Y_0\) among these outside partners, with
\[
|X_0|\ge\lfloor\deg_\Gamma(x)/3\rfloor,
\qquad |Y_0|\ge\lfloor D\log N/3\rfloor.
\]
If either bound is zero the corresponding set may be empty.

Choose an integer \(L_d\) that is a sufficiently large absolute multiple of \(1+d\). Take the \(\min(|A|,\lfloor |Y_0|/L_d\rfloor)\) highest-total-degree vertices of \(A\) and the \(\min(|B|,\lfloor |X_0|/L_d\rfloor)\) highest-total-degree vertices of \(B\) as seeds. Close the seed sets within their own parts by the preceding procedure. The enlarged anchors of \(B\), if nonempty, have \(h_B\le 2|X_0|/L_d\) vertices and at most \(d h_B\) edges. They fit in the complement on \(X_0\) using \(R(C_4,J)=O(e(J)+v(J))\), since \(X_0\) lies in a link. For the enlarged anchors of \(A\), with \(h_A\le2|Y_0|/L_d\), Theorem 20 gives \(R(K_4^*,J)=O((1+d)h_A+(1+d)^{5/2})\), including isolated vertices by padding. The first term uses at most half the pool if \(L_d\) is large enough. For the second,
\[
|Y_0|\ge D\log N/3-1
>\lambda N(\log N)^{3/2}/(3\sqrt m)-1
\]
is more than a sufficiently large constant times \((1+d)^{5/2}\). Indeed \(N\ge C(1+d)m/6\) and \((1+d)^{3/2}=O(m^{3/8})\) in this range. Thus both anchor embeddings exist, with all cross-edges blue.

Finish \(B\) in its reverse deletion order. Internal earlier neighbors block at most \(4d\Delta\) positions. If any residual vertex of \(B\) exists, its total degree is at most \(2m/(1+\lfloor |X_0|/L_d\rfloor)\), and its already embedded neighbors in \(A\) have images of red degree at most \(\deg_\Gamma(x)\le3(|X_0|+1)\). Thus cross-edges block \(O(L_dm)\) positions even if \(X_0\) was too small for a seed. Then finish \(A\) in its own reverse deletion order. Its earlier internal neighbors again block at most \(4d\Delta\) positions. Each residual vertex of \(A\) has degree at most \(2m/(1+\lfloor |Y_0|/L_d\rfloor)\), and all images on the other side have red degree at most \(\Delta\le3(|Y_0|+1)\). Again the cross-neighbor cost is \(O(L_dm)\). Adding at most \(2m\) used positions, both greedy extensions fit by the choices of \(\Delta\) and \(N\).

**Few poor pairs and high average degree.** If there are fewer than \(2ND\log N\) poor pairs and \(D>\lambda N\sqrt{\log N/m}\), the choice of \(C\) ensures \(D>K\sqrt{m\log N}\) for a sufficiently large absolute \(K\). Put \(N'(x)=\{y\in N_\Gamma(x):\deg_\Gamma(y)\le\deg_\Gamma(x)\}\). Write \(r_x=|N'(x)|\) and let \(P_x\) count poor pairs inside \(N'(x)\). We have \(\sum_x r_x\ge ND/2\) and \(\sum_x P_x\le4ND\log N\), because each poor pair has at most two common neighbors. Averaging \(16\log N(r_x-\deg_\Gamma(x)/8-D/8)-P_x\) gives a root with \(r_x\ge \deg_\Gamma(x)/8,D/8\) and \(P_x\le16r_x\log N\). Each two-edge path in the link on \(N'(x)\) has a poor pair of endpoints by Lemma 7. The link is \(C_4\)-free, so no pair is counted twice. Jensen's inequality then bounds its average degree by \(O(\sqrt{\log N})\). Trimming gives a set \(U\) of size at least \(r_x/2\) and maximum red degree \(O(\sqrt{\log N})\).

Embed the \(\min(\lfloor |U|/4\rfloor,v(H))\) highest-degree target vertices inside \(U\). Place the first \(\min(\lceil\sqrt m\rceil,\lfloor |U|/4\rfloor,v(H))\) in a red-independent set in \(U\) by Turán. Later vertices of the head have degree at most \(2\sqrt m\) and fit greedily because \(|U|=\Omega(K\sqrt{m\log N})\). Head images all have red degree at most \(\deg_\Gamma(x)\le8r_x\). Embed the remaining vertices of the target among the host vertices of red degree at most \(2D\), of which there are at least \(N/2\). These new vertices have target degree \(O(m/r_x)\), and all already used images have red degree \(O(r_x)\), so only \(O(m)\) positions are blocked.

**Low average degree.** If \(D\le \lambda N\sqrt{\log N/m}\), let \(W\) contain the host vertices of red degree at most \(2D\), so \(|W|\ge N/2\). Choose a red-independent set \(I\) in \(W\). If \(D\le\sqrt N\), Turán gives \(|I|\ge\Omega(N/(1+D))\), so \((4mD)/(|I|+1)=O(m)\). If \(D>\sqrt N\), (3) gives \(|I|=\Omega(N\log N/D)\), so \((4mD)/(|I|+1)\le C_1\lambda^2 N\) for an absolute \(C_1\). Place the highest-degree vertices in \(I\) and extend greedily within \(W\). Subsequent target vertices have degree at most \(2m/(|I|+1)\), so either bound, plus at most \(2m\) used positions, is below \(N/2\) at our choices of \(\lambda,C\). This completes the proof. ∎

# Part VI (2026-12-24)

## Theorem 25. Symmetric Cayley hosts

Let \(G\) be a finite group and \(S\subseteq G\setminus\{1\}\) inverse-closed and invariant under conjugation. In the Cayley graph \(\Gamma\) with \(x\sim y\) when \(x^{-1}y\in S\), if \(\Gamma\) is \(K_4^*\)-free then every edge has codegree at most two. In particular, its complement contains every \(m\)-edge graph with no isolated vertices provided \(|G|\ge 8m+1\). This applies to every undirected Cayley graph on an abelian group.

**Proof.** Left translations, right translations and inversion are automorphisms under the stated assumptions. For example, the difference after right translation is conjugate to the original difference, and the difference \(xy^{-1}\) after inversion is conjugate to \((x^{-1}y)^{-1}\). Therefore
\[
r_{xy}(w)=xw^{-1}y
\tag{10}
\]
is an automorphism swapping \(x,y\). If \(x,y\) are tips of a diamond of spine \(uv\), Lemma 7 says that \(\{u,v\}\) is their common neighborhood and hence is invariant under \(r_{xy}\).

By translating, take a proposed spine to be \(\{1,v\}\) with \(v\ne1\). For distinct tips \(x,y\) the preceding condition gives \(xy=r_{xy}(1)\in\{1,v\}\) and likewise \(yx\in\{1,v\}\). The products are equal, since either one of them being the identity forces the other to be the identity. With three distinct tips \(x,y,z\), the three products \(xy,xz,yz\) are now distinct by cancellation and the established commutativity of the tips. This contradicts their membership in \(\{1,v\}\).

Hence every red link has maximum degree at most two. If the red maximum degree is \(D\ge1\), a maximum-degree link contains an independent set of size at least \(\lceil D/3\rceil\). Place that many highest-degree target vertices there, or all of the target if it is smaller. Each remaining target vertex has degree at most \(6m/D\), so at most \(6m+2m\) positions are blocked in a greedy extension. The edgeless red graph case is immediate. ∎

## Theorem 26. Random vertex sampling from symmetric Cayley hosts

Let \(\Gamma\) range over Cayley graphs as in Theorem 25, with ambient order \(M\to\infty\). Retain vertices independently at rate \(\pi\) to get \(X\), and put \(n_0=\pi M\) and \(L=\log(2M)\). There is an absolute \(c>0\) with the following properties.

1. If \(\pi M^{3/5}L^{1/5}\to\infty\), then with probability tending to one, either \(\Gamma[X]\) contains \(K_4^*\) or its complement contains every graph with at most \(c n_0\) edges and no isolated vertices.
2. If \(\pi M^{3/5}L^{6/5}\to\infty\), then with probability tending to one, either \(\Gamma[X]\) contains \(K_4^*\) or its complement contains a clique of order at least \(c\sqrt{n_0}\).

The ambient Cayley graph need not be \(K_4^*\)-free.

**Sampling estimates.** Put \(p=1-\sqrt{1-\pi}\), so \(X=X_1\cup X_2\) for independent Bernoulli-\(p\) vertex sets, and \(p\in[\pi/2,\pi]\). Write \(n=pM\) and \(D=p\Delta(\Gamma)\). Both sampling hypotheses give \(n\ge M^{1/3}\) for large \(M\), and thus \(\log n\asymp L\). The ambient graph is regular. With probability tending to one, \(|X_1|\in[n/2,2n]\), and for every ambient vertex its degree into \(X_1\) is \(O(D+L)\), by Chernoff bounds. Also, if \(D\ge c_1\sqrt n\) for any fixed \(c_1>0\), then with probability tending to one the average degree of \(\Gamma[X_1]\) is \(\Theta(D)\). The expectation of its edge count is \(M\Delta(\Gamma)p^2/2\), and its variance is \(O(M\Delta(\Gamma)p^2+M\Delta(\Gamma)^2p^3)\) by independence of edge indicators on disjoint vertex sets. The relative variance tends to zero in the claimed range.

Fix \(k=K L/p\) for a sufficiently large absolute \(K\). With high probability, any pair with ambient codegree greater than \(k\) has at least three common neighbors in \(X_1\), by a binomial lower tail and a union bound. Call pairs of distinct vertices of ambient codegree at most \(k\) eligible. For each \(w\) let \(J_w\) count ordered eligible pairs \((x,y)\) of its ambient neighbors with \(x,y,u=yw^{-1}x\) three distinct vertices all in \(X_1\). When \(D\ge c_1\sqrt n\), with high probability, simultaneously for all \(w\),
\[
J_w\le B_0,\quad
B_0=
\begin{cases}
O(1)&\text{if }pD^2\le M^{-1/20},\\
O(pnL+L^2)&\text{otherwise}.
\end{cases}
\tag{11}
\]
To prove (11), fix a list of \(O(L)\) three-colorings of \(G\) such that every ordered triple of distinct vertices has colors \(1,2,3\) in that order in a positive absolute fraction of the colorings. Independent uniform colorings and Chernoff bounds on the at most \(M^3\) triples give such a list. For each fixed coloring, \(w\), and color-3 vertex \(u\), the eligible pairs with \(x\) of color 1 and \(y\) of color 2 form a matching of size at most \(\Delta(\Gamma)\), since the equation \(u=yw^{-1}x\) determines either endpoint from the other. After exposing colors 1 and 2 in \(X_1\), the number of surviving pairs for each \(u\) is \(O(pD+L)\) with high probability simultaneously over all the colorings, \(w,u\), by binomial upper tails. The sum of these surviving-pair counts over color-3 vertices is \(O((D+L)^2)\), by the degree counts into the two exposed color classes and the fact that each pair determines \(u\).

For a second bound on this sum, there are at most \(Mk\) ordered eligible pairs in any ambient link. Indeed the sum of these link counts over \(w\) is at most \(M^2 k\) by the eligibility condition, and transitivity makes all link counts equal. For a fixed coloring, expose the color-1 sample and count eligible pairs with their first endpoint sampled and their second endpoint of color 2. The expectation is at most \(pMk=O(ML)\) and the weights in this Bernoulli sum are at most \(\Delta(\Gamma)\le M\). The sum is \(O(ML)\) with failure probability at most \(M^{-4}\) by the exponential Markov bound. In this bound for weights at most \(b\) and sum of mean \(\mu\), division by \(b\) and exponential Markov at parameter one give \(O(\mu+bL)\). On the same high-probability event the number of surviving preceding endpoints for each color-2 vertex is \(O(D+L)\) by a binomial upper tail. Expose the color-2 sample. The pair count now has conditional mean \(O(pML)=O(nL)\) and weights \(O(D+L)\), hence is \(O(nL+(D+L)L)=O(nL)\) with failure probability at most \(M^{-4}\). Here \(D\le n\) and \(L=o(n)\). These bounds hold simultaneously by a union bound.

Finally expose color 3. The count for this coloring and \(w\) has conditional mean \(O(pnL)\) by the second bound on the sum of weights. Its individual weights are \(O(pD+L)\) by the matching estimate. The exponential Markov bound gives \(O(pnL+L^2)\) with failure probability at most \(M^{-4}\). Union bound and average over the list of colorings to obtain the second regime of (11).

In the first regime of (11), the mean \(pD\) of each surviving-pair count is at most \(M^{-1/20}\), as \(D\ge1\) for large \(M\). Hence all individual counts are \(O(1)\), by the binomial upper tail at a sufficiently large constant and a union bound over \(O(M^2L)\) counts. The weighted sum after the color-3 exposure has conditional mean \(O(pD^2)=O(M^{-1/20})\) and individual weights \(O(1)\). After normalizing the weights to \([0,1]\), the exponential Markov bound at parameter \((\log M)/40\) gives failure probability at most \(M^{-4}\) for exceeding another sufficiently large constant. Union bound and average over the colorings as before.

**Missing witnesses.** Condition on \(X_1\) satisfying the estimates, and write \(F=\Gamma[X_1]\), \(a=\alpha(F)\). We need only consider \(F\) that is \(K_4^*\)-free, with \(D\ge c_1\sqrt n\) and \(a\le \kappa D\) for a sufficiently small absolute \(\kappa>0\). Turán's bound on each red link and Cauchy's inequality give
\[
3T(F)=\sum_{v}e(F[N_F(v)])
\ge \tfrac12\sum_{v}\left(\frac{\deg_F(v)^2}{a}-\deg_F(v)\right)
\ge c_2 nD^2/a .
\]
Write \(c_e\) for an edge's codegree and \(Z=\sum_{e}\binom{c_e}{2}\) for the diamond count. Since \(\sum_e c_e=3T(F)\) and \(e(F)=\Theta(nD)\), the mean edge codegree is \(\Omega(D/a)\). Taking \(\kappa\) sufficiently small ensures both \(Z\ge c_3 nD^3/a^2\) and \(Z\ge12T(F)\), with room to spare.

For an edge \(uv\) and an ordered pair of its tips \(x,y\), at most two choices of \(y\) for each \(u,x\) give \(r_{xy}(u)\in\{u,v\}\), since \(y\mapsto xu^{-1}y\) is injective. Thus at most \(2\sum_e c_e=6T(F)\) unordered diamonds have \(r_{xy}\) preserving the spine, even if we designate either ordering of their tips deterministically. For every other diamond choose a vertex \(w\in\{r_{xy}(u),r_{xy}(v)\}\setminus\{u,v\}\). It is a common ambient neighbor of \(x,y\), so \(w\notin X_1\) and adding it creates \(K_4^*\). A fixed \(w\) can be assigned at most \(B_0\) diamonds. Their tip pairs are eligible by Lemma 7 and the lower-tail event for ambient codegrees greater than \(k\). The chosen spine vertex giving \(w\) is \(yw^{-1}x\), and the two tips determine their unique spine in \(F\). Consequently there are at least \(c_4 nD^3/(a^2 B_0)\) distinct missing witnesses. The probability that \(X_2\) contains none of them is at most
\[
\exp\left(-c_4\frac{pnD^3}{a^2 B_0}\right).
\tag{12}
\]

**Application to targets.** Set \(m_0=\lfloor c n_0\rfloor\) for a sufficiently small absolute \(c\) and suppose the complement of \(F\) misses some target \(H\) with at most \(m_0\) edges. Placing highest-degree target vertices in an independent set and extending greedily shows \(a=O(c(D+L))\). Indeed, if \(a<v(H)\), the remaining target degree is at most \(2m_0/(a+1)\) and at most \(2m_0\le4cn\) vertices are already used. If \(a\ge v(H)\) the embedding is immediate. Turán now gives \(D=\Omega(\sqrt n)\) and \(a=O(cD)\). The estimates on \(F\) thus apply, and \(c\) can be chosen so that \(a\le\kappa D\). In fact (3) gives \(a=\Omega(n\log(2+D)/D)\), so \(D=\Omega(\sqrt{n\log n})\).

In the second regime of (11), the magnitude in (12) is at least a constant times
\[
\min\left\{\frac{D}{L},\frac{pnD}{L^2}\right\}.
\]
The first term tends to infinity. Also either \(D/\sqrt n\ge L^3\) or \(pn^{3/2}\ge L^3\), since otherwise \(pD^2\le L^9/\sqrt n\le M^{-1/20}\) for large \(M\). Here \(D/\sqrt n=\Omega(L^{1/2})\) and \(pn^{3/2}=p^{5/2}M^{3/2}\gg L^{-1/2}\), so \(pnD/L^2=(pn^{3/2})(D/\sqrt n)/L^2\) tends to infinity in this regime. In the first regime the magnitude in (12) is \(\Omega(pnD)\), which also tends to infinity by the same lower bounds on the two factors. A target missing from \(\overline{\Gamma[X]}\) must also be missing from \(\overline F\), so the argument uses only the existence of a missing target and requires no union bound over targets.

**Clique targets at lower sampling rates.** If \(a\le c'\sqrt n\) for a sufficiently small absolute \(c'\), Turán forces \(D=\Omega(\sqrt n)\) and (3) then forces \(D=\Omega(\sqrt n L)\). Thus \(a\le\kappa D\) for large \(M\). The magnitude in (12) in the second regime of (11) is \(\Omega(\min\{D^3/(nL),pD^3/L^2\})\), which tends to infinity by \(D=\Omega(\sqrt n L)\), \(pD^2>M^{-1/20}\), and \(n\ge M^{1/3}\). In the first regime it is \(\Omega(pD^3)=\Omega(pn^{3/2}L^3)\), which tends to infinity under the second sampling hypothesis. The event \(\alpha(\Gamma[X])\le c'\sqrt{n_0/2}\) implies the required bound on \(a\), and reducing the absolute \(c\) if necessary gives the second conclusion. ∎

## Theorem 27. Host bounds from the nonedge codegrees

Let \(F\) be a \(K_4^*\)-free graph on \(n\) vertices with \(e>0\) edges and \(T\) triangles. Let \(s_2\) count unordered nonedges of codegree two, and set \(Q=(2/n^2)\sum_{xy\notin E(F),\,x<y}\operatorname{codeg}(x,y)\). Write \(f(b)=(1+b)/\log(2+b)\). There is an absolute \(C\) such that \(\overline F\) contains every \(m\)-edge target without isolated vertices if any of the following bounds holds:
\[
n\ge Cm f(3T/e),\qquad
n\ge Cm f(\sqrt{s_2/e}),\qquad
n\ge Cm\left(1+\frac{Q}{\log(2+n)}\right).
\tag{13}
\]
In particular a \(K_4^*\)-free host in which all nonedges have the same codegree has an absolute linear bound. A sequence of hosts missing some \(m\)-edge targets with \(n/m\to\infty\) must have both \(s_2/e\to\infty\) and \(Q/\log(2+n)\to\infty\).

**Proof.** Write \(d_x=\deg_F(x)\) and \(D=2e/n\). In the first bound, put \(B=1+3T/e\). For each \(x\) let \(W_x=\{y\in N_F(x):d_y\le d_x\}\), \(r_x=|W_x|\) and \(E_x=e(F[W_x])\). Then \(\sum_x r_x\ge e\) and \(\sum_x E_x\le3T\). Since \(\sum_x(d_x+D)=4e\), the sum of
\[
r_x-\frac{d_x+D}{8}-\frac{E_x}{4B}
\]
over \(x\) is positive. Take a vertex with a positive summand. Its \(r_x\) controls both \(d_x\) and \(D\) up to a factor of eight, and \(F[W_x]\) has average degree at most \(8B\). By (3) in its average degree form, \(F[W_x]\) has an independent set \(I\) of size at least \(c r_x/f(3T/e)\). Map the highest-degree target vertices into \(I\), then extend in the set of host vertices of degree at most \(2D\), which has size at least \(n/2\). Each residual target vertex has degree at most \(2m/(|I|+1)\), and all used images have degree at most \(16r_x\). Thus the number of already used or red-adjacent positions is \(O(m f(3T/e))\). The first bound in (13) makes the extension possible.

For the second bound, let \(c_{uv}\) be the codegree of a red edge \(uv\). If \(c_{uv}\ge3\), its common neighborhood is independent. Indeed an edge between two common neighbors gives a \(K_4\) on them and \(u,v\), and a third common neighbor of \(u,v\) can subdivide \(uv\). By Lemma 7, all unordered pairs of tips of these edges are distinct nonedges of codegree two. It follows that
\[
\sum_{uv\in E(F)}(c_{uv}-2)_+^2\le 2s_2.
\]
As \(\sum_{uv\in E(F)}c_{uv}=3T\), Cauchy's inequality gives \(3T/e\le2+\sqrt{2s_2/e}\). The first bound now implies the second after changing the absolute constant.

For the last bound, count two-edge paths by their endpoints. Since every link is \(C_4\)-free, \(6T=2\sum_x e(F[N_F(x)])\le O(\sum_x d_x^{3/2})\). Consequently
\[
n^2 Q=\sum_x d_x(d_x-1)-6T\ge \tfrac12\sum_x d_x^2-O(n).
\]
By Cauchy's inequality this gives \(D^2=O(1+nQ)\). Take the set \(W\) of host vertices of degree at most \(2D\). Its independent set bound from (3) is \(|I|\ge c n\log(2+D)/(1+D)\). Place the highest-degree target vertices in \(I\) and extend greedily in \(W\). The number of occupied or red-adjacent positions at each step is at most \(2m+4mD/(|I|+1)\), hence at most
\[
O\left(m\left(1+\frac{D^2}{n\log(2+D)}\right)\right)
=O\left(m\left(1+\frac{Q}{\log(2+n)}\right)\right).
\]
For the equality use \(D\le\sqrt n\) and \(D>\sqrt n\) separately. This proves the last bound of (13). If the common codegree of all nonedges is at most two, \(Q\le2\). If it exceeds two, \(s_2=0\). The edgeless and complete cases are immediate, the latter having at most four vertices. ∎

## Theorem 28. Edge deletions from symmetric Cayley hosts

Let \(\Gamma\) be a Cayley graph as in Theorem 25 and let \(F\) be a \(K_4^*\)-free spanning subgraph obtained by deleting \(r\) edges. Write \(n=|V(F)|\). There is an absolute \(C\) such that \(\overline F\) contains every \(m\)-edge target without isolated vertices whenever
\[
n\ge Cm\,\frac{1+\sqrt{r/n}}{\log(2+\sqrt{r/n})}.
\tag{14}
\]
In particular deleting \(O(n)\) edges gives a linear bound even when deletion destroys transitivity and the ambient Cayley graph contains \(K_4^*\).

**Proof.** Let \(\Delta\) be the degree of \(\Gamma\), and let \(e=e(F)>0\) and \(T\) be the edge and triangle counts of \(F\). Write \(Z=\sum_{uv\in E(F)}\binom{\operatorname{codeg}_F(u,v)}2\). As in Theorem 26, at most \(6T\) diamonds have their spines preserved by their chosen tip reflections. For every other diamond, a reflected spine vertex \(w\) outside the spine is an ambient common neighbor of the tips \(x,y\). Since \(F\) is spanning and \(K_4^*\)-free, at least one of \(wx,wy\) is a deleted edge. Assign the diamond to one such deletion.

Any deleted edge \(wx\) is assigned at most \(2\Delta\) diamonds. There are two choices of which endpoint served as \(w\). With this choice fixed there are at most \(\Delta\) choices of the other tip \(y\in N_\Gamma(w)\). For each pair of tips, Lemma 7 gives at most one diamond of \(F\). It follows that \(Z\le6T+2\Delta r\). Since \((3T)^2\le e(2Z+3T)\), we obtain
\[
3T/e=O\left(1+\sqrt{\Delta r/e}\right).
\]
If \(r\le e\), then \(\Delta=2(e+r)/n\le4e/n\), giving \(3T/e=O(1+\sqrt{r/n})\).

If \(r>e\), then \(\Delta<4r/n\), and \(F\) has \(C_4\)-free links. The number of edges in each link is at most a constant times \(\sqrt{\Delta}\) times the order of the link. Summing over the links gives \(3T/e=O(\sqrt{\Delta})=O(\sqrt{r/n})\). In either case use the first host bound in (13). The edgeless case holds directly. ∎

# Part VII (2026-12-24)

## Theorem 29. Stronger logarithmic savings for arbitrary targets

For every \(m\)-edge graph \(H\) without isolated vertices and \(m\ge3\),
\[
R(K_4^*,H)=O\left(\frac{m^{5/4}}{(\log m)^{5/4}}\right).
\tag{15}
\]
If \(R(K_4^*,K_t)\le At^2\) for all \(t\), then
\[
R(K_4^*,H)=O_A\left(m^{13/12}(\log m)^{5/12}\right).
\tag{16}
\]

**Unconditional bound.** Write \(L=\log m\) and let \(F\) be \(K_4^*\)-free on \(n=\lceil C m^{5/4}/L^{5/4}\rceil\) vertices, for an absolute constant \(C\) to be chosen. Work with large \(m\). Write \(D\) for the average red degree. As in Theorem 27, the vertices of red degree at most \(2D\) form a set \(W\) of size at least \(n/2\), containing an independent set \(I\) of size \(\Omega(n\log(2+D)/(1+D))\) by (3). Place the highest-degree target vertices in \(I\) and greedily extend inside \(W\). At each step the number of blocked positions is at most \(2m+4mD/(|I|+1)\). If \(D\le\sqrt n\), this is \(O(m)\). If \(\sqrt n<D\le\varepsilon n\sqrt{L/m}\), it is \(O(m+\varepsilon^2 n)\), since \(\log n=\Theta(L)\). Both cases allow the extension when \(\varepsilon>0\) is a sufficiently small absolute constant and \(m\) is large.

In the remaining case \(D>\varepsilon n\sqrt{L/m}\), the ratio \(s_2/e\) in (13) is at most \(n/D=O(\sqrt{m/L})\). Consequently \(f(\sqrt{s_2/e})=O(m^{1/4}/L^{5/4})\), where \(f(b)=(1+b)/\log(2+b)\) is increasing. The second bound in (13) gives the embedding for sufficiently large \(C\), proving (15).

**Conditional degree reduction.** Assume \(A\ge1\) in the clique hypothesis, and let \(n=\lceil C_A m^{13/12}L^{5/12}\rceil\). Suppose the target is missing. Lemma 8 gives an induced graph \(F_0\) on at least \(n/2\) vertices of maximum degree at most \(D_0=24(mn)^{1/3}\). Set \(r=K_A(m/L)^{2/3}\), with \(K_A\) chosen sufficiently large below. If the average red degree in \(F_0\) is less than \(2r\), it has an induced subgraph on at least \(n/4\) vertices of maximum degree at most \(4r\).

Otherwise prune vertices of current degree less than \(r\) to obtain a nonempty induced graph \(W\) of minimum degree at least \(r\). The diamond count of Lemma 10 gives \(x\in V(W)\) of red degree \(\delta\ge r\), with \(s\) vertices of codegree exactly two with \(x\) in \(W\), and a red link subset \(U\subseteq N_W(x)\) of size at least \(3\delta/4\) and maximum red degree at most \(\sqrt{16s/\delta+4}\). Indeed, choose \(x\) such that the sum over the edges \(xy\) of \(\binom{\operatorname{codeg}_W(x,y)}{2}\) is at most \(s\), which exists by summing over all \(x\) and applying Lemma 7. Trim as in Lemma 10.

Let \(B\) be the target vertices of degree above \(n/(16D_0)\). It suffices to place \(H[B]\) inside \(\overline W\). The remaining target vertices then fit in \(\overline{F_0}\) greedily, with at most \(n/16+2m<n/2\) positions blocked. We have
\[
|B|\le32mD_0/n=O_A(m^{11/18})=o(r).
\]
Here and below all asymptotic comparisons are as \(m\to\infty\) with \(A\) and the constants fixed.

If \(F[U]\) has maximum red degree \(b_0\le m^{1/10}\), place the highest-degree vertices of \(B\) in an independent set of \(U\) of size at least \(|U|/(1+b_0)\) by Turán, or place all of \(B\) there if it fits. Subsequent vertices have degree at most \(2m(1+b_0)/|U|\). Inside \(U\) the red blocking cost is \(O(m(1+b_0)^2/\delta)=o(\delta)\), leaving room after accounting for \(|B|=o(\delta)\) occupied positions. We henceforth assume \(b_0>m^{1/10}\), which forces \(s>4\delta\) for large \(m\).

Let \(Y\) be the codegree-two vertices lying outside \(N_W(x)\). We have \(|Y|\ge3s/4\), and every \(y\in Y\) has exactly two neighbors in \(N_W(x)\). Restrict \(U\) to \(U_0\) by deleting vertices with more than \(16s/\delta\) neighbors in \(Y\). At most \(\delta/8\) are deleted, so \(u=|U_0|\ge5\delta/8\). If the maximum red degree in \(U_0\) has fallen to at most \(m^{1/10}\), the preceding greedy argument works in \(U_0\) as well. Otherwise put \(j=\lfloor\sqrt{s/(4A)}\rfloor\) and let \(J\) consist of the \(\min(j,|B|)\) highest-degree target vertices of \(B\).

First pack \(H[B\setminus J]\) into the complement of the red graph on \(U_0\), using the packing theorem in Theorem 21. The red graph on \(U_0\) lies in \(N_W(x)\), so it is \(C_4\)-free and every neighborhood is bipartite as required. Denote the two maximum degrees by \(a,b\), respectively, padding the target with isolated vertices if needed. If either degree is zero the packing is immediate. Otherwise
\[
a\le2m/(j+1),\qquad m^{1/10}<b\le O(\sqrt{s/\delta}),\qquad ab\le O(\sqrt A\,m/\sqrt\delta).
\]
Write \(c>0\) for the absolute constant in the packing theorem. If \(ab\le cu\), this suffices. Otherwise \(a\ge c u/b=\Omega(\delta^{3/2}/\sqrt n)>m^{1/10}\) for sufficiently large \(m\), so \(\log\min(a,b)\ge L/10\). As \(\delta\ge K_A(m/L)^{2/3}\), choosing \(K_A\) sufficiently large in terms of \(A\) ensures \(ab\le (cL/10)u\). This proves that the packing exists.

All images used so far have red degree into \(Y\) at most \(16s/\delta\). As \(|B|\le\delta/32\) for large \(m\), their union of red neighbors removes at most \(s/2\) vertices from \(Y\). At least \(s/4\) remain, and the clique hypothesis gives a red-independent set of size \(j\) there. Use it to embed \(J\), completing \(H[B]\).

Thus the large-average-degree case always gives the target. If the target is missing, there is an induced \(F_1\) on at least \(n/4\) vertices of maximum red degree at most \(4r\).

**Conditional embedding after reduction.** Apply Lemma 11 to \(F_1\) as in Theorem 17, with \(\beta=\varepsilon'\sqrt{L/m}\) for a sufficiently small absolute \(\varepsilon'>0\). Take \(q=\lceil\beta^{-1}\log |V(F_1)|\rceil+1\) and \(k=\lceil q\log |V(F_1)|\rceil\). The clique hypothesis guarantees the needed independent \(k\)-sets, rounding \(A\) up to an integer. The size condition holds since \(6Ak^2=O_A(mL^3)=o(n)\). We obtain \(U'\subseteq V(F_1)\) with \(|U'|\ge c_A n/(\sqrt m L^{3/2})\) and maximum induced degree below \(\beta |U'|\).

Use the sparse-set embedding of Theorem 17 on the target vertices of degree greater than \(|V(F_1)|/(32r)\). Their number is \(O(mr/n)\), at most \(|U'|/4\) if \(C_A\) is large enough. This follows from
\[
m^{3/2}rL^{3/2}=K_A m^{13/6}L^{5/6}\quad\text{and}\quad n^2\ge C_A^2 m^{13/6}L^{5/6}.
\]
Also \(|U'|\ge m^{0.55}\) for large \(m\), as needed for the sparse-set embedding. Greedily place the remaining vertices in \(F_1\)'s complement, blocking at most \(|V(F_1)|/8+2m\) positions per step. This contradicts the missing target. Increase the constants for bounded \(m\). ∎

## Corollary 30. Transfer from improved clique bounds

Suppose \(R(K_4^*,K_t)\le A t^\kappa\) for all \(t\), for fixed \(A\ge1\) and \(2\le\kappa<5/2\). For every \(m\)-edge target \(H\) without isolated vertices,
\[
R(K_4^*,H)=O_{A,\kappa}\!\left(
m^{(7+3\kappa)/(2(5+2/\kappa))}
(\log(2m))^{(9\kappa-13)/(2(5+2/\kappa))}
\right).
\tag{17}
\]
Thus any power improvement on the clique exponent \(5/2\) also improves the arbitrary-target exponent \(5/4\).

**Proof.** Put \(\lambda=1/2-1/\kappa\). In the conditional degree reduction of Theorem 29, take \(r=K_{A,\kappa}(m n^\lambda/L)^{2/3}\). Use \(j=\lfloor(s/(4A))^{1/\kappa}\rfloor\) in the protected pool \(Y\). Then the degree product to pack \(H[B\setminus J]\) is \(O_{A,\kappa}(m s^\lambda/\sqrt\delta)\), at most \(O_{A,\kappa}(m n^\lambda/\sqrt\delta)\). If the product fails the constant-factor packing condition, its two factors are still above \(m^{1/10}\) for large \(m\). For the target degree factor use \(\Omega(\delta^{3/2}/\sqrt n)=\Omega_{A,\kappa}(m/(L n^{1/\kappa}))\). The choice of \(r\) now gives the logarithmic packing condition exactly as before. The small red degree case uses \(r\ge K_{A,\kappa}(m/L)^{2/3}\), and \(|B|=O(m^{4/3}n^{-2/3})=o(r)\). This proves the reduction to an induced host of order at least \(n/4\) and maximum degree \(4r\).

In Lemma 11, replace \(M=Ak^2\) by \(M=\lceil A k^\kappa\rceil\) and \(u=N/(30Ak)\) by \(u=Nk/(30M)\). Its proof uses only \(N\ge6M\), every \(M\)-set containing an independent \(k\)-set, and this value of \(u\). Keep \(k\asymp\sqrt m L^{3/2}\) and the same sparsity threshold. Then \(M=O_{A,\kappa}(m^{\kappa/2}L^{3\kappa/2})=o(n)\), since the power of \(m\) in (17) exceeds \(\kappa/2\) by \((5-2\kappa)/(2(5+2/\kappa))>0\). The sparse set has size \(\Omega_{A,\kappa}(n/k^{\kappa-1})\), and it suffices that \(n^2\) exceeds a suitable constant times \(mrk^{\kappa-1}\). Substituting \(r\) and \(k\), this is ensured by
\[
n^{2-2\lambda/3}\ge C_{A,\kappa}\,m^{5/3+(\kappa-1)/2}L^{3(\kappa-1)/2-2/3},
\]
which gives the exponents in (17). At this scale \(n/k^{\kappa-1}=m^{1/2+\xi+o(1)}\) with \(\xi=(5-2\kappa)/(2(5+2/\kappa))>0\). The sparse-set embedding in Theorem 17 works for this size by taking its constant \(b_0\) in \(\beta=b_0\sqrt{L/m}\) sufficiently small in terms of \(\xi\). Indeed then \(\log(2+\beta|U|)\ge (\xi/2)L\) for large \(m\), which is the only place that proof used the threshold \(|U|\ge m^{0.55}\). The remaining greedy extension is unchanged. ∎

## Proposition 31. Square-root independence in graphs built from a quotient

Partition a graph \(F\) into nonempty sets \(V_i\). Let \(T\) be a graph on the indices such that all edges of \(F\) between different sets project to edges of \(T\). Suppose every neighborhood in \(T\) has fractional chromatic number at most \(r\). Then
\[
\alpha(F)^2\ge\frac{1}{r+1}\sum_i\alpha(F[V_i])^2.
\tag{18}
\]
In particular if \(T\) is triangle-free and each part has independence number at least \(c\sqrt{|V_i|}\), then \(\alpha(F)\ge c\sqrt{|V(F)|/2}\). The part sizes may differ, and the red edges across pairs of parts may be chosen adversarially.

**Proof.** Give index \(i\) weight \(w_i=\alpha(F[V_i])\) and let \(A\) be a maximum independent-set weight in \(T\). Combining independent sets from the selected parts shows \(\alpha(F)\ge A\). For each \(i\) the neighborhood weight is at most \(r A\): a fractional coloring of that neighborhood covers each vertex with total weight at least one, and each independent set in the fractional coloring weighs at most \(A\).

Give vertex \(i\) an independent exponential clock of rate \(w_i\), and select all vertices whose clocks ring before those of their neighbors. The selected set is independent. The probability of selecting \(i\) is \(w_i/(w_i+\sum_{j\in N_T(i)}w_j)\). Its expected weight is therefore at least \(\sum_i w_i^2/((r+1)A)\), since \(w_i\le A\). The expected weight is at most \(A\), proving (18). ∎

# Part VIII (2026-12-24)

## Lemma 32. Judicious partitions with bounded edge weights

Let \(J\) be a graph with edge weights in \([0,1]\) and total weight \(M\). Write \(h(M)=(\sqrt{1+8M}-1)/2\). Given nonnegative numbers \(p_1,\dots,p_t\) summing to one, there is a partition \(V(J)=B_1\cup\dots\cup B_t\) such that the weight induced by \(B_i\) is at most
\[
\frac{p_i h(M)(p_i h(M)+1)}{2}.
\tag{19}
\]

**Proof.** This is the weighted version of the biased split argument of [Bollobás and Scott, Theorem 2](https://people.maths.ox.ac.uk/~scott/Papers/bipartitions.pdf). Consider two parts of shares \(p,q>0\) with \(p+q=1\). Start with a partition \(A,B\) minimizing \(q w(A)+p w(B)\), where \(w(S)\) denotes the total weight induced by \(S\). Hence \(q d_A(v)\le p d_B(v)\) for \(v\in A\), where \(d_S(v)\) is the sum of the edge weights from \(v\) to \(S\). The corresponding inequality also holds for \(v\in B\) with the parts interchanged. Put
\[
\alpha=w(A)-p^2M,\qquad \beta=w(B)-q^2M,\qquad a=\frac{pq h(M)}2.
\]
If \(\alpha,\beta\le a\), the claimed bounds hold. Otherwise swap \(A,B\) and \(p,q\) if needed to arrange \(\alpha>a\).

While \(\alpha>a\), move from \(A\) to \(B\) a vertex of minimum positive weighted degree \(\delta\) in \(A\). The inequality \(q d_A(v)\le p d_B(v)\) is preserved for the vertices remaining in \(A\). It implies, before a move, that the cut has weight at least \(2(q/p)w(A)\). After the move the cut still has weight at least \(2(q/p)w(A)+(1-q/p)\delta\), with \(w(A)\) here the old value. Indeed, summing the inequality on the vertices left in \(A\) gives at least \((q/p)(2w(A)-\delta)\) weight to the old \(B\), and the moved vertex contributes \(\delta\) more. The new excess of \(B\) is at most
\[
\frac{q\delta-(1+q)\alpha}{p}.
\]
Because every edge weight is at most one, the positive weighted degree vertices of \(A\) number at least \(\delta+1\). Thus \(w(A)\ge\delta(\delta+1)/2\) and \(\delta\le h(p^2M+\alpha)\). We have \(h(p^2M+a)=p h(M)\), and \(h(M+z)-h(M)\le2z\) for \(z\ge0\). These give
\[
\frac{q\delta-(1+q)\alpha}{p}\le a-(\alpha-a)\le a.
\]
The moves terminate with \(\alpha\le a\), and the last move ensures \(\beta\le a\). This proves the two-part assertion, since \(p^2M+a=(p h(M))(p h(M)+1)/2\) and the corresponding identity holds for \(q\). For multiple parts, split off \(p_1\) and iterate with shares \(p_i/(1-p_1)\) on the remainder. Its total weight \(M'\) satisfies \(h(M')\le (1-p_1)h(M)\), so the same bound follows inductively. Shares zero may be assigned empty parts. ∎

## Theorem 33. Linear universality across a quotient of bounded edge codegree

Fix \(c_0>0\) and an integer \(k\ge0\). Let \(F\) be a \(K_4^*\)-free graph on \(n\) vertices partitioned into sets \(V_i\), with all edges between distinct sets supported on a graph of the indices in which every edge has codegree at most \(k\). Assume that for every \(i\) and every \(U\subseteq V_i\), the complement of \(F[U]\) contains every graph with at most \(c_0 |U|\) edges and no isolated vertices. Then there exists \(c>0\) depending only on \(c_0,k\) such that \(\overline F\) contains every graph with at most \(cn\) edges and no isolated vertices. The parts may have arbitrary sizes. The case \(k=0\) permits every triangle-free quotient.

**Triangle count.** Let \(G\) be any induced subgraph of \(F\), with parts of sizes \(s_i\), edge count \(e\) and triangle count \(T_G\). Put \(S=\sum_i s_i^2\). Then
\[
T_G=O_k(S+e+\sqrt{eS}).
\tag{20}
\]
In one part there are \(O(s_i^2)\) triangles by the diamond count. In fact, if a graph on \(s\) vertices has \(e'\) edges and \(Z'\) diamonds, then \(Z'\le\binom{s}{2}\) by Lemma 7 and \((3T')^2\le e'(2Z'+3T')\) by Cauchy's inequality. For an edge \(uv\) between different parts, its common neighbors lie in at most \(k+2\) parts, including the endpoint parts. If the counts in these parts are \(d_1,\ldots,d_{k+2}\), allowing zeros, set \(D_{uv}=\sum_i\binom{d_i}{2}\). By Lemma 7, no same-part tip pair can be used twice, so \(\sum_{uv\text{ between parts}} D_{uv}\le S/2\). The bound \(d_i\le1+\sqrt{2\binom{d_i}{2}}\) and Cauchy's inequality give \(\sum_i d_i\le(k+2)+\sqrt{2(k+2)D_{uv}}\). Sum this over the cross-edges with Cauchy's inequality. Every triangle meeting more than one part contributes at least twice, proving (20).

**Embedding.** Take a target \(H\) with \(1\le m\le cn\) edges, where \(c\) will be sufficiently small. If it is missing, Lemma 8 gives an induced red graph \(G\) on at least \(n/2\) vertices with maximum degree at most \(\Delta_0=24(mn)^{1/3}\). Let \(B\) consist of the target vertices of degree above \(n/(16\Delta_0)\), and put \(b=|B|\). If \(b=0\) the entire target fits greedily. Otherwise it suffices to place \(H[B]\), since a remaining vertex has at most \(n/16+2m<|V(G)|\) blocked positions. The degree sum gives \(b\le32m\Delta_0/n\).

Set \(s_0=\max\{\lceil n^{1/3}\rceil,\lceil b^2/m\rceil\}\). We have \(s_0=O(n^{1/3})\), since \(b^2/m=O(m^{5/3}n^{-4/3})\). Call a part of \(G\) small when its size is less than \(s_0\). If the small parts contain at least \(n/4\) vertices in total, restrict to their induced union on \(n'\ge n/4\) vertices. Its average red degree \(D\le\sqrt{n'}\) is handled by trimming to degrees at most \(2D\), placing the highest-degree target vertices in a Turán independent set and extending greedily as in Theorem 27. If \(D>\sqrt{n'}\), then \(S\le n' s_0=O(e)\), where \(e=n'D/2\), so (20) gives \(T_G/e=O(k+2)\) for this induced union. The first bound in (13) embeds \(H\) there for \(c\) at most a sufficiently small absolute multiple of \(1/(k+2)\).

Otherwise at least \(n/4\) vertices of \(G\) lie in parts of size \(s_i\ge s_0\). Apply the weighted independent-set bound in the proof of Proposition 31 to the quotient on those parts, with weights \(\sqrt{s_i}\). Every quotient neighborhood has maximum degree at most \(k\), so its fractional chromatic number is at most \(k+1\). We obtain a red-anticomplete family of parts, indexed by \(I\), with \(W=\sum_{i\in I}\sqrt{s_i}\ge\sqrt{n/(4(k+2))}\).

Put \(\lambda=\min\{1,m/b^2\}\), so \(\lambda s_i\ge1\) for each selected part. On the vertices of \(B\), give each pair \(uv\) weight \((\mathbf1_{\{uv\in E(H[B])\}}+\lambda)/2\). Each weight is at most one and their sum \(M\) is at most \(m\). Apply Lemma 32 with \(p_i=\sqrt{s_i}/W\) to get sets \(B_i\). The induced weight in \(B_i\) is at most
\[
m p_i^2+p_i\sqrt{m/2}
\ \le\ 4(k+2)(m/n)s_i+\sqrt{2(k+2)(m/n)s_i}.
\]
For sufficiently small \(c\) this is at most \(\tfrac12\min\{c_0,1/2\}\,s_i\). Consequently \(e(H[B_i])\le c_0s_i\) and \(\lambda\binom{|B_i|}{2}\le s_i/2\), the latter forcing \(|B_i|\le s_i\) by \(\lambda s_i\ge1\). By the assumption on induced subsets of the original parts, \(H[B_i]\) embeds into the corresponding blue part, with any isolated vertices placed in unused positions. All cross-edges of \(H[B]\) are blue in the chosen family. Extend over the rest of \(H\) greedily as above. ∎

**Dependence on the local edge budget.** Put \(a=\min(c_0,1/2)\). When \(n\ge (16/a)^3\), the proof only uses induced subsets of the parts of size at least \(n^{1/3}\), and one may take \(c=\epsilon a/(k+2)\) for a sufficiently small absolute \(\epsilon>0\). Indeed, the chosen parts have \(s_i\ge n^{1/3}\ge16/a\). If \(m/n\le \epsilon a/(k+2)\), the induced weight bound divided by \(s_i\) is at most \(4\epsilon a+\sqrt{2\epsilon a/s_i}\le a/2\).

## Corollary 34. Iterated partitions

Fix \(k\) and \(c_0>0\). Suppose a \(K_4^*\)-free graph \(F\) on \(n\) vertices has a recursive partition of depth at most \(d\). At each nonterminal part, all edges between its children are supported on a quotient of maximum edge codegree at most \(k\). In each terminal part, every induced subgraph \(F[U]\) has a complement containing all targets of at most \(c_0|U|\) edges without isolated vertices.

There are constants \(A,L>1\), depending only on \(k,c_0\), such that for \(n\ge\exp(A3^d)\), the complement of \(F\) contains every target with at most \(\min(c_0,1/2)L^{-d}n\) edges without isolated vertices. At fixed depth this is a linear bound, with the restriction on small \(n\) absorbed into the constant. For any fixed \(0<\gamma<1/\log 3\), depth \(d\le\gamma\log\log n\) gives a budget \(c n/(\log n)^{\gamma\log L}\) for all sufficiently large \(n\).

**Proof.** An induced subgraph inherits the depth bound and quotient conditions. Put \(c_j=\min(c_0,1/2)L^{-j}\), and choose \(L\) large enough that \(c_j\le\epsilon c_{j-1}/(k+2)\) in the preceding estimate. Induct on depth. At depth \(j\), if \(n\ge\exp(A3^j)\), then every induced subgraph of a child that is used in the large-part case has order at least \(n^{1/3}\ge\exp(A3^{j-1})\). Hence it supplies the required \(c_{j-1}\) budget by induction. Choose \(A\) large enough that \(\exp(A3^j)\ge(16/c_{j-1})^3\) for all \(j\ge1\). The dependence on the local edge budget gives the claimed induction. The final assertion uses \(3^d\le(\log n)^{\gamma\log 3}=o(\log n)\). ∎

## Proposition 35. Large books in every large induced subgraph

There is a sequence of \(K_4^*\)-free graphs on \(n\to\infty\) vertices with maximum degree \(O(n^{49/80})\) and complements containing every graph of at most \(cn\) edges without isolated vertices, for an absolute \(c>0\), with the following property. For every fixed \(\eta>0\) and integer \(t\), all sets of size at least \(\eta n\) have average degree \(\Omega_\eta(n^{49/80})\) and contain an edge with at least \(t\) common neighbors in the set. In particular one cannot always find an induced subgraph of constant relative order and bounded maximum edge codegree in a \(K_4^*\)-free host.

**Proof.** We first construct an internal graph on \(q\) vertices. Fix a book size \(t\ge2\) and \(0<\eta<1\). Take a random \((t+2)\)-uniform hypergraph with edge probability \(q^{1-(t+2)+1/10}\). Every set of size \(\lceil\eta q\rceil\) has expected \(\Theta_{t,\eta}(q^{11/10})\) hyperedges. A Chernoff bound and a union bound show that all such sets have at least half their means with high probability. The expected number of pairs of distinct hyperedges intersecting in at least two vertices is \(O_t(q^{1/5})\). The expected number of Berge triangles is \(O_t(q^{3/10})\), since three distinct hyperedges with three specified distinct pairwise intersection vertices use at most \(3(t+2)-3\) vertices. Delete one hyperedge from every pair or Berge triangle of these types. By Markov's inequality this deletes at most \(q^{1/2}\) hyperedges with high probability. Thus the remaining hypergraph is linear, has no Berge triangle and has an edge in every \(\lceil\eta q\rceil\)-set.

On each hyperedge put a book with \(t\) pages, namely an edge joined to \(t\) mutually nonadjacent vertices. Take the union of these ordinary graphs to obtain \(Q\). Every triangle in \(Q\) lies in one hyperedge. Indeed three distinct hyperedges supporting its three edges would form a Berge triangle, and two distinct hyperedges cannot both contain two of its vertices by linearity. Consequently every diamond lies in one hyperedge. A common neighbor of its tips outside that hyperedge would give two further hyperedges supporting the two edges to the tips. Those hyperedges are distinct by linearity and would form a Berge triangle with the book hyperedge. Within a book the two tips of a diamond have just its spine as their common neighborhood. This proves that \(Q\) is \(K_4^*\)-free. By choosing \(t\to\infty\) and \(\eta\to0\) sufficiently slowly with \(q\), obtain a sequence of internal graphs such that every fixed positive fraction of their vertices contains books of unbounded size.

Use \(Q\) as the internal graph in the construction of Theorem 22, keeping the same triangle-free blow-up \(T\) of order \(q^3\) and independent perfect matchings across edges of \(T\). That proof of \(K_4^*\)-freeness applies unchanged because all triangles remain within single copies and the tips of a diamond cannot share an external neighbor. The average degree lower bound in fixed-fraction sets uses only the matchings, and the maximum degree is at most the base maximum degree plus \(q-1\). Some copy contains a fixed positive fraction of its vertices in any such set, giving the stated book. Finally the independent set provided by the neighbors of a maximum-degree base vertex is still available, and the same greedy extension in Theorem 22 proves the linear edge budget. ∎

# Part IX (2026-12-25)

## Theorem 36. Large average edge codegree in every large induced subgraph

Fix \(1/2<\theta<1\). There are regular \(K_4^*\)-free graphs \(F\) of increasing orders \(n\), of degrees \(D=\Theta(n^\theta)\), with the following properties.

- For every fixed \(\eta>0\), every induced subgraph on at least \(\eta n\) vertices has average degree \(\Omega_\eta(D)\) and average edge codegree tending to infinity uniformly over those subgraphs.
- The complement of \(F\) contains every graph of at most \(cn\) edges without isolated vertices, for an absolute \(c>0\).

Here the average edge codegree in a graph with \(e>0\) edges and \(T\) triangles is \(3T/e\). Thus a large induced subgraph of bounded average edge codegree need not exist even when the host is regular and satisfies a linear bound.

**A finite graph with many triangles on every edge.** For each prime power \(q\) we use a regular finite \(K_4^*\)-free graph \(J_q\) in which every edge belongs to exactly \(q+1\) triangles. Consider the one-skeleton of the affine building of \(\mathrm{PGL}_3(\mathbb F_q((t)))\). The links are the point-line incidence graphs of \(\mathrm{PG}(2,q)\), and the complex is a clique complex. In particular every vertex has degree \(2(q^2+q+1)\) and each edge is in \(q+1\) triangles. These building facts and a lattice acting simply transitively on vertices are given in [Lubotzky, Samuels and Vishne, Sections 2 and 4](https://arxiv.org/abs/math/0406217).

The one-skeleton is \(K_4^*\)-free. Give the building its standard CAT(0) metric with unit edges. Two triangles of a diamond lie in one apartment by the apartment axiom. In that triangular tiling their tips \(x,y\) have distance \(\sqrt3\), and the midpoint \(z\) of their geodesic is the midpoint of the spine edge. If \(w\) is any common neighbor of the tips, the CAT(0) midpoint inequality gives
\[
d(w,z)^2\le \tfrac12 d(w,x)^2+\tfrac12 d(w,y)^2-\tfrac14d(x,y)^2=\tfrac14.
\]
Take an apartment containing \(w\) and the spine edge. In its triangular tiling the only vertices within distance \(1/2\) of this edge midpoint are the two endpoints. The diamond criterion of Lemma 7 therefore excludes \(K_4^*\).

To obtain \(J_q\), take a sufficiently locally injective finite quotient. In detail, the simply transitive lattice identifies the one-skeleton with a Cayley graph with a finite generating set given by the neighbors of a vertex. The lattice is linear, using the faithful conjugation representation of the projective linear group on matrices, so it is residually finite. One can also see this by taking a finitely generated ring containing its generator and inverse entries and reducing to finite residue fields, avoiding a nonzero entry of the difference from the identity for each element to be separated. Choose a finite-index normal subgroup avoiding every nonidentity word of length at most five. This preserves each induced radius-two ball, including every edge and its triangle count. Any \(K_4^*\) is contained in such a ball around a spine vertex, so the finite Cayley quotient \(J_q\) has the claimed properties.

**A regular hypergraph with no short Berge cycle.** Fix \(J_q\), write \(r=|V(J_q)|\) and \(d=\deg(J_q)\), and let \(M\) be a large prime. There is a set \(A\subseteq[0,\lfloor M/(2r)\rfloor]\) of size \(M^{1-o(1)}\) with no solution of
\[
a x+b y=(a+b)z,\qquad a,b\in\mathbb Z_{\ge1},\quad a+b\le r,
\]
except \(x=y=z\). Use a Behrend sphere of digit vectors with \(\ell=\lfloor\sqrt{\log M}\rfloor\) coordinates in \([0,L-1]\), where \(L=\lfloor(M/(2r))^{1/\ell}/(4r)\rfloor\). The base \(2rL\) makes each of the displayed equations carry-free and keeps the encoded values below \(M/(2r)\). A common squared norm retains at least \(L^\ell/(\ell L^2+1)=M^{1-o(1)}\) vectors. Strict convexity of squared norm forbids nontrivial convex combinations on that sphere.

Put \(n=rM\) and retain any \(\lfloor n^\theta/d\rfloor\) elements of \(A\), still denoting that set by \(A\). On \([r]\times\mathbb F_M\) take the hyperedges
\[
E_{u,a}=\{(i,u+i a):1\le i\le r\},\qquad u\in\mathbb F_M,\quad a\in A.
\]
The hypergraph is regular of degree \(|A|\) and linear, since two vertices in distinct roles determine \(u,a\). It contains no Berge triangle. Indeed, the three intersection vertices of a Berge triangle must have distinct roles. Write them in order \(i<j<k\), with slopes \(a_{ij},a_{jk},a_{ik}\) on the three respective hyperedges. The differences of their second coordinates would give
\[
(j-i)a_{ij}+(k-j)a_{jk}=(k-i)a_{ik}
\]
modulo \(M\), and then over the integers by the slope range. The digit-set property makes all three slopes equal, which forces the hyperedges sharing a point to be identical. This proves the claim.

**Randomly labeled copies of the finite graph.** Put an independently uniformly labeled copy of \(J_q\) on each hyperedge and let \(F\) be the union of these graphs. The degree is \(d|A|\), since hyperedges meeting at a vertex are otherwise disjoint. Every triangle lies within one hyperedge: otherwise its supporting hyperedges violate either linearity or the absence of Berge triangles. Every diamond lies in one hyperedge as its triangles share a red edge. An external witness adjacent to both its tips would supply two different hyperedges meeting the original hyperedge at the two tips and meeting each other at the witness. This is again a forbidden Berge triangle. Hence \(F\) is \(K_4^*\)-free and every edge belongs to exactly \(q+1\) triangles.

Fix \(U\subseteq V(F)\) of size at least \(\eta n\). By hypergraph regularity the mean occupancy of a hyperedge by \(U\) is at least \(\eta r\). At least an \(\eta/2\) fraction of the \(M|A|\) hyperedges have occupancy at least \(\eta r/2\). For \(r\ge 12/\eta\), the expected fraction of the triangles of \(J_q\) appearing inside \(U\) in each such hyperedge is bounded below by a positive constant depending only on \(\eta\). The fraction is a random variable in \([0,1]\), independent across hyperedges. Bounded-variable concentration gives
\[
T(F[U])\ge c_\eta T(J_q)M|A|
\]
except with probability \(\exp(-c'_\eta M|A|)\) for constants \(c_\eta,c'_\eta>0\). Since \(M|A|\gg rM\) for fixed \(q\) as \(M\to\infty\), a union bound gives the inequality for every \(U\) of that size simultaneously. Together with \(e(F[U])\le e(J_q) M|A|\) and \(3T(J_q)=(q+1)e(J_q)\), this gives average edge codegree at least \(c_\eta(q+1)\). It also gives \(e(F[U])\ge c_\eta e(J_q) M|A|\) since an edge of \(F[U]\) belongs to at most \(q+1\) triangles. This proves the lower bound on average degree. Take \(q\to\infty\) and select the primes \(M\) sufficiently large by a diagonal choice over \(\eta=1/j\).

Finally, each role of the hypergraph is a red-independent set of size \(M\). At each stage take \(M\) large enough that \(M\ge D\), possible since \(\theta<1\). Place the \(D\) highest-degree target vertices there or all vertices if fewer. Each remaining vertex then blocks at most \(2m\) positions by red adjacency, plus at most \(2m\) used positions. This proves the absolute linear bound in the complement. ∎

**Consequence for host reductions.** In these examples none of the three statistics \(3T/e\), \(s_2/e\) and \(Q/\log(2+n)\) from Theorem 27 stays bounded on an induced subgraph of fixed positive relative order. The first assertion is Theorem 36. For the second, the proof of Theorem 27 gives \(3T/e\le2+\sqrt{2s_2/e}\), and its proof of the last bound gives \(Q\ge D^2/(C n)-O(1/n)\) for an absolute \(C\). The order and degree in these formulas are those of the induced subgraph. Since \(D=\Omega_\eta(n^\theta)\) on that subgraph and \(\theta>1/2\), its \(Q/\log(2+n)\) tends to infinity. In particular an approach seeking any one of the bounded-statistic situations in (13) on a fixed positive fraction of the host cannot prove the general statement. In this family the separate supply of a large independent set proves universality.

## Theorem 37. Linear bounds for two-part targets with internal cores

Fix \(d\ge0\) and \(K>0\). Let \(H\) have \(m\ge2\) edges and no isolated vertices. Suppose there is a partition \(A\sqcup B\) and core sets \(A_0\subseteq A\), \(B_0\subseteq B\). In each part the vertices outside its core admit an order with at most \(d\) neighbors in the core or earlier in that order, counting only neighbors within the part. Put \(L_m=\log(2m)\) and suppose
\[
R(K_4^*,H[A_0])\le K\sqrt m\, L_m^{3/2}\log(2+L_m),
\qquad
R(C_4,H[B_0])\le K\sqrt{m L_m}.
\tag{21}
\]
The Ramsey numbers here include isolated core vertices, and are taken as one for an empty core. Then \(R(K_4^*,H)=O_{d,K}(m)\).

**Host preparation.** Start with \(Cm\) vertices for a large constant \(C=C(d,K)\), and apply the degree regularization in Theorem 24. The induced red host \(\Gamma\) has \(N\ge Cm/6\) vertices, average degree \(D\), and maximum degree \(\Delta\le D\log N\). We may assume \(\Delta=O(m)\) by using \(R(C_4,H)=O(m)\) in any sufficiently large link. Write \(L=\log N\). As in the low-average-degree case of Theorem 24, the complement contains any target here when \(D\le \lambda N\sqrt{L/m}\), for an absolute \(\lambda>0\) sufficiently small. Suppose \(D>\lambda N\sqrt{L/m}\), and set \(u=D^2/m\) and \(\tau=\lambda N\sqrt{L/m}/8\).

Let \(W\) be the vertices of ambient degree at least \(\tau\). The induced red graph on \(W\) has at least \(ND/2-N\tau>3ND/8\) edges. Call an unordered pair poor if its ambient codegree is at most two, and let \(P\) count poor pairs with both vertices in \(W\). For a small fixed absolute \(\gamma>0\), we split at
\[
P=\gamma ND\,u\log(2+u).
\tag{22}
\]

**Few poor pairs.** For \(x\in W\), let \(V_x\) consist of the neighbors in \(W\) of ambient degree at most \(\deg_\Gamma(x)\). Write \(r_x=|V_x|\) and let \(p_x\) count poor pairs inside \(V_x\), taking both as zero for \(x\notin W\). We have \(\sum_x r_x\ge3ND/8\) and \(\sum_x p_x\le2P\). Averaging
\[
r_x-\frac{\deg_\Gamma(x)+D}{16}
     -\frac{p_x}{16(1+P/(ND))}
\]
gives a root with positive value. Its \(r_x\) is at least each of \(\deg_\Gamma(x)/16,D/16\), and \(p_x=O(r_x(1+P/(ND)))\). Each two-edge path in the induced link on \(V_x\) has a poor pair as endpoints by Lemma 7, and no pair occurs twice since the link is \(C_4\)-free. Counting paths by their centers and using convexity therefore gives a subset \(U\subseteq V_x\) of size at least \(r_x/2\) and maximum red degree \(t=O(\sqrt{1+P/(ND)})\).

For \(P\le\gamma ND\,u\log(2+u)\), this satisfies
\[
\frac{m(1+t)^2}{|U|^2\log(2+t)}=O(\gamma)
\tag{23}
\]
for large \(m\). In fact \(u\ge\lambda^2(N/m)^2 L\to\infty\), \(|U|\ge D/32\), and the increasing function \((1+t)^2/\log(2+t)\) is \(O(\gamma u)\) at the upper bound \(t=O(\sqrt{1+\gamma u\log(2+u)})\). Put the highest-degree target vertices in an independent set of \(U\) given by (3), and greedily place the rest of a head of \(\min(\lfloor |U|/4\rfloor,v(H))\) highest-degree target vertices in \(U\). The red blocking cost in this greedy step is \(O(m(1+t)^2/(|U|\log(2+t)))\), less than \(|U|/2\) for small \(\gamma\). Place the remaining vertices among the host vertices of ambient degree at most \(2D\). Their target degrees are \(O(m/|U|)\), and all earlier images have ambient degree \(O(|U|)\), so the blocking cost is \(O(m)\). This embeds \(H\).

**Many poor pairs.** Orient the poor pairs counted by \(P\) toward the endpoint of larger ambient degree, breaking ties arbitrarily. Some \(x\in W\) has at least \(P/N\) such partners of ambient degree at most \(\delta=\deg_\Gamma(x)\). At least \(P/(2N)\) lie outside the link of \(x\), since \(P/N\gg D L\ge\Delta\) for large \(m\) by (22) and \(u\ge\lambda^2(N/m)^2L\). Each has at most two red neighbors in the link. Choose \(X\) of size \(\lfloor\delta/4\rfloor\) in the link and choose at least half these outside partners as \(Y\) so \(X,Y\) are red-anticomplete. This follows by averaging a uniform \(X\), for which each partner avoids its neighbors with probability at least \(1/2\). We have, with absolute implicit constants,
\[
|X|=\Omega(\delta)\ge \Omega(C\sqrt{m L_m}),
\qquad
|Y|\ge\Omega(\gamma D u\log(2+u))
     \ge\Omega(\gamma C^3\sqrt m\,L_m^{3/2}\log(2+L_m)).
\tag{24}
\]
Also every image in \(Y\) has ambient red degree at most \(\delta\), and \(\Delta=O(|Y|)\).

In \(A\) choose its core \(A_0\) and a seed set of the highest-total-degree vertices of \(A\setminus A_0\), with size \(\min(|A\setminus A_0|,\lfloor |Y|/L_d\rfloor)\) for a sufficiently large constant \(L_d\). In \(B\) use \(B_0\) and the symmetric seed choice with \(|X|\). Close each seed set within its core-deleted graph as in Theorem 24. The closure has at most twice as many vertices as the seed set. In reverse deletion order a remaining vertex has at most \(4d\) neighbors in its own closure or earlier tail, plus at most \(d\) neighbors in its original core.

Embed \(A_0\) and its closure into the complement on \(Y\). The closure inherits the original order with at most \(d\) neighbors in \(A_0\) or earlier in the order. By Theorem 20 their joint Ramsey demand is \(O_d(R(K_4^*,H[A_0])+|\text{closure}|+1)\). To see this, the number of incident edges outside the core is at most \(d|\text{closure}|\), and in (6) the core order and degeneracy are at most its Ramsey demand. Isolated vertices can be padded. The demand fits by (21), (24) and the choices of \(C,L_d\).

Embed \(B_0\) and its closure into the complement on \(X\). This is a \(C_4\)-free red host, so after trimming to at least half its vertices it has maximum induced red degree \(O(\sqrt{|X|})\). By (21) and (24) the core fits in this trimmed graph, and the closure fits greedily in its inherited order. Each placement blocks at most \(d\,O(\sqrt{|X|})\) positions by red edges, and the core and closure together use at most \(|X|/4\) positions for sufficiently large \(C,L_d\) and \(m\).

Finish \(B\) and then \(A\) in reverse deletion order. At most \(5d\Delta=O_d(m)\) positions are blocked by earlier neighbors within the same part. A remaining \(B\)-vertex has total degree at most \(2m/(1+\lfloor|X|/L_d\rfloor)\), and its already placed neighbors in \(A\) have images of red degree at most \(\delta=O(|X|)\). Hence crossing edges block \(O(L_dm)\) positions. For a remaining \(A\)-vertex use \(|Y|\) and \(\Delta=O(|Y|)\) in exactly the same bound. The choices of \(C\) and \(N\) leave room after counting used positions. This proves the theorem, with an enlarged constant for bounded \(m\). ∎

For instance, take each core to be the vertices incident to any internal edge, so \(d=0\). Write \(a=e(H[A])\) and \(b=e(H[B])\). By (15) and \(R(C_4,J)=O(e(J)+v(J))\), the two core conditions hold whenever
\[
a=O\bigl(m^{2/5}L_m^{11/5}\,(\log(2+L_m))^{4/5}\bigr),
\qquad b=O(\sqrt{m L_m}).
\]
Under the quadratic clique hypothesis, (16) increases the first allowed bound to
\[
a=O\bigl(m^{6/13}L_m\,(\log(2+L_m))^{12/13}\bigr).
\]
