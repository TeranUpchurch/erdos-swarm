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
