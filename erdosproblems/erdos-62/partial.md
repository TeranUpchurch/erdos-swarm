> Recovered from the agent log because the save was blocked. Not refereed.

# Erdős Problem 62: a partial result (one host arbitrary, the other "blow-up rich")

**Question.** If χ(G₁)=χ(G₂)=ℵ₁, must G₁ and G₂ have a common subgraph of chromatic number 4 (or even ℵ₀)?

"Subgraph" means not necessarily induced. For a finite graph H and t ≥ 1, the blow-up H[t] has vertex set
V(H)×{1..t}, with (x,i)~(y,j) iff xy ∈ E(H). H is loopless. "F→H" means there is a homomorphism from F to H.

## Results

**Theorem 1.** Let χ(G)=ℵ₁, k ≥ 1, and let H be any finite graph with χ(H)>k. Then G has a finite subgraph F
with χ(F)>k and F→H.

**Theorem 2.** Let χ(G₁)=χ(G₂)=ℵ₁, with G₂ otherwise arbitrary.
(a) If there is a finite H with χ(H) ≥ 4 such that G₁ contains H[t] for every t, then G₁ and G₂ have a common
finite subgraph of chromatic number exactly 4.
(b) If for every k there is a finite H_k with χ(H_k) ≥ k such that G₁ contains H_k[t] for every t, then G₁ and
G₂ have a common countable subgraph of chromatic number exactly ℵ₀.

**Theorem 3.** Let w be a word with n zeros and n ones, starting with 0. Let G_w be the graph on [ω₁]^n in which
two *disjoint* n-sets a, b are adjacent iff the increasing enumeration of a∪b, marking elements of one of the two
sets by 0 and of the other by 1, reads w. Then χ(G_w)=ℵ₁ and G_w satisfies the hypothesis of 2(b). Hence every
graph of chromatic number ℵ₁ has a common ℵ₀-chromatic subgraph with every G_w (and with every
ℵ₁-chromatic graph containing some G_w).

## Proof of Theorem 1

Suppose every finite F ⊆ G with F→H is k-colourable. Fix a proper colouring π: V(G)→ω₁ (it exists as χ(G)=ℵ₁).
For ψ: ω₁→V(H) let G^ψ be the spanning subgraph of G with edge set
{uv ∈ E(G) : ψ(π(u))ψ(π(v)) ∈ E(H)}. The map ψ∘π is a homomorphism G^ψ→H.

**Forcing.** Let P be the set of finite partial functions from ω₁ to V(H), ordered by reverse inclusion, and let Ψ
be the name of the generic function ω₁→V(H). In the extension, any finite subgraph F of G^Ψ is a finite subgraph
of G, so it lies in the ground model, and F→H. By assumption F is k-colourable. By the de Bruijn–Erdős theorem,
applied in the extension, G^Ψ is k-colourable. So there is a P-name c such that every condition forces
"c is a proper colouring of G^Ψ with colours 1..k".

**Finite supports.** Fix v ∈ V(G). We find a finite partial function q_v: ω₁∖{π(v)}→V(H) and a function
c_v: V(H)→{1..k} such that for every h ∈ V(H)

  q_v ∪ {(π(v),h)} ⊩ c(v)=c_v(h).

Enumerate V(H)=h₁,…,h_r and start with q⁰=∅. Given q^{i-1} with π(v) ∉ dom q^{i-1}, extend
q^{i-1}∪{(π(v),h_i)} to a condition deciding c(v), call the decided value c_v(h_i), and let q^i be that condition
with the pair (π(v),h_i) removed. Put q_v=q^r. Since q_v ⊇ q^i, the displayed statement holds for every h_i.

**A countable partition.** Let * be a symbol not in V(H). There is a countable family 𝒢 of functions
ω₁→V(H)∪{*} such that every finite partial function from ω₁ to V(H)∪{*} is extended by a member of 𝒢.
(This is a case of the Engelking–Karłowicz theorem. Directly: identify ω₁ with a set of ℵ₁ points of 2^ω, and
let 𝒢 be the functions x ↦ f(x↾m) with m<ω and f: 2^m→V(H)∪{*}. There are countably many. Given a finite partial
function, take m so large that the restrictions to m of the points of its domain are distinct.)

For each v, s_v = q_v ∪ {(π(v),*)} is a finite partial function, as π(v) ∉ dom q_v. Choose g_v ∈ 𝒢 extending s_v.
Partition V(G) according to the pair (g_v,c_v). There are countably many classes and χ(G)>ℵ₀, so some class is not
independent. Take an edge uv of G inside a class, with common values g=g_u=g_v and c*=c_u=c_v.

**Contradiction.** The function c*: V(H)→{1..k} is not a proper colouring of H, as χ(H)>k. So there is an edge hh'
of H with c*(h)=c*(h'). Let

  r = q_u ∪ q_v ∪ {(π(u),h),(π(v),h')}.

This is a function:
- q_u and q_v agree on common arguments, since both are contained in g.
- g(π(u))=g(π(v))=*, while g takes values in V(H) on dom q_u ∪ dom q_v. So neither π(u) nor π(v) is in
  dom q_u ∪ dom q_v.
- π(u) ≠ π(v), as π is proper and uv is an edge.

So r ∈ P. It extends q_u∪{(π(u),h)} and q_v∪{(π(v),h')}, so r ⊩ c(u)=c*(h)=c*(h')=c(v). Also r forces
Ψ(π(u))Ψ(π(v))=hh' ∈ E(H), hence uv ∈ E(G^Ψ). This contradicts that c is forced to be proper. ∎

*Remark.* The proof uses only ℵ₀ < χ(G) ≤ 2^{ℵ₀}. No extra axiom is used: the conclusion concerns finite subgraphs
of G, and the contradiction is derived in the ground model from the forcing relation.

*Consequence.* Taking for H a finite graph with χ(H)>k and no odd cycle of length ≤ g, every ℵ₁-chromatic graph has
finite subgraphs of chromatic number >k without odd cycles of length ≤ g.

## Proof of Theorem 2

**(a)** Apply Theorem 1 to G₂ with k=3: there is a finite F ⊆ G₂ with χ(F) ≥ 4 and a homomorphism f: F→H.
Let t=|V(F)| and number V(F) by 1..t. The map x ↦ (f(x), number of x) is an injective homomorphism F→H[t], so F is
isomorphic to a subgraph of H[t] ⊆ G₁. Deleting vertices one at a time lowers the chromatic number by at most 1 per
step, so F has a subgraph of chromatic number exactly 4.

**(b)** Choose finite graphs F_1, F_2, … with χ(F_k) ≥ k, with copies in G₁ that are pairwise disjoint and copies in
G₂ that are pairwise disjoint. Suppose F_1,…,F_{k-1} are chosen, using finite vertex sets S₁ ⊆ V(G₁) and
S₂ ⊆ V(G₂). The graph G₂−S₂ still has chromatic number ℵ₁. By Theorem 1 it has a finite subgraph F_k with
χ(F_k) ≥ k and F_k→H_k. G₁ contains H_k[|F_k|+|S₁|]. Removing S₁ deletes at most |S₁| vertices from each of its
parts, so a copy of H_k[|F_k|], and hence of F_k (as in (a)), remains in G₁−S₁. The disjoint union of the F_k is a
subgraph of both graphs and has chromatic number ℵ₀. ∎

## Proof of Theorem 3

**χ(G_w)=ℵ₁.** The upper bound is |[ω₁]^n|=ℵ₁. For the lower bound, let c: [ω₁]^n→ω. Write Qα for "for uncountably
many α<ω₁". A countable union of countable sets is countable, so if Qα (∃i φ_i(α)) then ∃i Qα φ_i(α). Every n-set
has a colour, so Qα₁…Qα_n ∃i c({α₁,…,α_n})=i holds (choosing the α's increasing). Moving ∃i outward n times gives an
i with Qα₁…Qα_n c({α₁,…,α_n})=i, where α₁<…<α_n. Now build a={a₁<…<a_n} and b={b₁<…<b_n} by reading w from left to
right. On reading 0 choose the next element of a, on reading 1 the next element of b, always larger than everything
chosen so far, and keeping true the remaining quantified statement for the sequence being extended. Each step is
possible because uncountably many choices are available. Then a and b are disjoint, adjacent in G_w, and
c(a)=c(b)=i. So c is not proper.

**Blow-ups.** Since χ(G_w) is infinite, by de Bruijn–Erdős G_w has a finite subgraph H_k with χ(H_k) ≥ k for each k.
Let β_0<…<β_{m-1} be the ordinals occurring in vertices of H_k. For t ≥ 1 and s<t map the copy (x,s) of the vertex
x={β_{j_1}<…<β_{j_n}} to x^s={ω·j_1+s<…<ω·j_n+s}. This is injective, since x^s determines s and all j_i. If xy is an
edge of H_k then x and y are disjoint, so for all s,s' the elements of x^s and y^{s'} lie in distinct blocks
[ω·j,ω·j+ω) and interleave exactly as those of x and y. So x^s y^{s'} is an edge of G_w, and H_k[t] ⊆ G_w.
Theorem 2(b) applies. ∎

## What remains

The question is **not** settled. It remains open when neither host contains all finite blow-ups of a single finite
graph of chromatic number ≥ 4. Theorem 1 gives F ⊆ G₂ and a homomorphism F→H for any chosen H ⊆ G₁, but the
homomorphism need not be injective, and without blow-ups in G₁ it need not give a copy of F in G₁. In particular
these theorems do not treat pairs of the sparse Komjáth–Shelah classes K^{n,e}. The G_w above are the full pattern
graphs, not those classes.

## Status and references

There is no computation in the argument. Novelty was judged only against `prior_art.md`, without a literature search.
Theorem 1, or its odd-girth consequence, may be known to specialists.

- N. G. de Bruijn, P. Erdős, *A colour problem for infinite graphs and a problem in the theory of relations*,
  Indag. Math. 13 (1951), 369–373.
- R. Engelking, M. Karłowicz, *Some theorems of set theory and their topological consequences*, Fund. Math. 57 (1965),
  275–285. (The case used is proved above.)
