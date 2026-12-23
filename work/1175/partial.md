# Erdős 1175: a consistent positive result for graphs without infinite cliques

## Statement

Conventions: θ is an infinite cardinal and κ = θ⁺. "Subgraph" means not necessarily induced.
For a graph G with a fixed well-order < of its vertices, N⁻(x) and N⁺(x) are the sets of smaller and larger neighbours of x.
Add(κ,ν) is the set of partial functions p: ν → 2 with |p| ≤ θ, ordered by reverse inclusion.

**Theorem.** Let V ⊨ ZFC + 2^θ = θ⁺ = κ, let ν > κ⁺ be a cardinal, and let W = V[g] with g generic for Add(κ,ν). In W, let G be a graph such that

1. χ(G) ≥ κ⁺,
2. |G| < ν, and the vertices have a well-order with |N⁻(x)| ≤ κ for all x,
3. G has no infinite clique.

Then G has a triangle-free subgraph H with χ(H) exactly κ.

**Corollary.** It is consistent with ZFC (θ = ω, κ = ℵ₁) that every graph with |G| = χ(G) = ℵ₂ and no infinite clique has a triangle-free subgraph of chromatic number exactly ℵ₁. (Order the vertices in type ω₂.) The same holds for κ = θ⁺ and |G| = χ(G) = θ⁺⁺, for any fixed infinite θ.

**What remains.** This is a consistency result, only for successor κ, and only for graphs satisfying (2) and (3). Problem 1175 asks about all graphs of chromatic number λ, in ZFC, for all uncountable κ. That is not settled here in either direction.

**Relation to the elementary bound.** Suppose every triangle-free subgraph of G has chromatic number ≤ θ, and every N⁻(x) has chromatic number ≤ μ, where μ ≥ θ. Label each edge y<x by the colour of y in a μ-colouring of N⁻(x). Each label class is triangle-free, so χ(G) ≤ θ^μ = 2^μ. In W this bound says nothing about χ(G) = κ⁺ when μ = κ, because 2^κ ≥ ν > κ⁺. The theorem concerns this range.

## Proof

### 0. Reduction to an intermediate model

Add(κ,ν) is closed under decreasing sequences of length ≤ θ. It has the κ⁺-chain condition, by the Δ-system lemma and 2^θ = κ. So cardinals are preserved, no new θ-sequences of ground model elements are added, and 2^θ = κ holds in W and in all intermediate models used below.

We may take the vertex set U of G to be an ordinal, ordered as in (2). By the chain condition, G and this order lie in V' = V[g↾A] for some A ⊂ ν with |A| = max(|G|, κ⁺) < ν. In V':

- 2^κ ≥ |A| ≥ |G|;
- χ(G) > κ, since a κ-colouring in V' would remain one in W;
- (2) and (3) hold.

The rest of the forcing, Add(κ, ν∖A), is the same poset computed in V or in V'. Reserve distinct coordinates in ν∖A, indexed by U×θ. For each x ∈ U fix in V' a surjection φ_x : 2^θ → [N⁻(x)]^{≤θ}. It exists because κ^θ = κ = 2^θ.

**Definition of H.** Let r: ν∖A → 2 be the generic function and f_x = φ_x(r(x,·)). By recursion on x, let E_x = f_x if f_x is independent in the part of H already defined, and E_x = ∅ otherwise. The edges of H are the pairs {y,x} with y ∈ E_x.

H is a subgraph of G. It is triangle-free: if z<y<x were a triangle, then z,y ∈ E_x would be adjacent, but E_x is independent. Each x has at most θ smaller H-neighbours, so greedy colouring gives χ(H) ≤ θ⁺ = κ.

It remains to show χ(H) > θ in W. Suppose not, and let ċ name a proper colouring of H with colours in θ. By the chain condition there is I ⊂ ν∖A containing the reserved coordinates, with |I| ≤ |G|·κ ≤ 2^κ, such that ċ is a Q-name, where Q = Fn(I,2,κ) is the set of partial functions of size ≤ θ. **From now on we work in V'.** Some p₀ ∈ Q forces that ċ: U → θ is a proper colouring of H.

### 1. Good conditions

Call p ∈ Q *good* if

- for each x ∈ U, dom p either contains {x}×θ or is disjoint from it (let D(p) be the set of x of the first kind), and
- if x ∈ D(p), then the set f_x computed from p is contained in D(p).

Facts:

- Good conditions are dense: close off in ω steps, adding at most θ coordinates at each step.
- Unions of decreasing sequences of good conditions of length ≤ θ are good. The union of two compatible good conditions is good.
- A good p determines E_x for all x ∈ D(p), by recursion, and E_x ⊂ D(p). So p determines H on D(p).

We may assume p₀ is good.

### 2. Linkedness (Engelking–Karłowicz)

**Claim.** There is K: Q → κ such that K(p) = K(q) implies that p and q are compatible.

*Proof.* Identify I with a subset of 2^κ. Given p ∈ Q, since |dom p| ≤ θ < κ and κ is regular, there is δ<κ such that the restrictions i↾δ (i ∈ dom p) are distinct. Let u = {(i↾δ, p(i)) : i ∈ dom p}, a partial function from 2^δ to 2 of size ≤ θ. The number of pairs (δ,u) is at most κ·κ^θ = κ, because 2^{|δ|} ≤ 2^θ = κ. Let K(p) code such a pair. If p and q have the same pair (δ,u), then p(i) = u(i↾δ) = q(i) for every i in both domains. ∎

### 3. A set with small upper neighbourhoods

**Claim.** There is B ⊂ U with χ(G[B]) > κ and χ(G[B∩N⁺(z)]) ≤ κ for every z ∈ B.

*Proof.* Otherwise put B₀ = U. Given B_n with χ(G[B_n]) > κ, choose z_n ∈ B_n such that B_{n+1} = B_n ∩ N⁺(z_n) has chromatic number > κ. Then {z_n : n<ω} is an infinite clique, contradicting (3). ∎

Both properties survive removing the ≤ θ points of D(p₀) from B, so assume B ∩ D(p₀) = ∅.

### 4. The construction for a single x

Fix x ∈ B. Build a decreasing sequence of good conditions p_i = p_i^x (i ≤ θ), starting with p₀ and with x ∉ D(p_i), together with a set I_x ⊂ θ and points y_i = y_i^x for i ∈ I_x. Take unions at limits. At stage i<θ, ask whether there are a good q ≤ p_i and y ∈ B∩N⁻(x) such that

> (∗) x ∉ D(q), y ∈ D(q), q ⊩ ċ(y) = i, and y is not H-adjacent (as decided by q) to any y_j with j ∈ I_x∩i.

If so, put i in I_x and let p_{i+1} = q, y_i = y for some such pair. If not, let p_{i+1} = p_i.

Let Y_x = {y_i : i ∈ I_x}. Then Y_x ⊂ N⁻(x)∩D(p_θ), |Y_x| ≤ θ, and p_θ decides that Y_x is independent in H. Since x ∉ D(p_θ), we can extend p_θ by values on {x}×θ that φ_x sends to Y_x. The result is good and decides E_x = Y_x. Extend it to a good r_x deciding ċ(x), say r_x ⊩ ċ(x) = m_x.

If m_x ∈ I_x, then r_x would force the H-neighbours y_{m_x} and x to have the same colour m_x, which is impossible. So m_x ∉ I_x, that is, **the answer at stage m_x was negative.**

### 5. Uniformisation

The digraph on B with an arrow from x to each point of D(r_x)∖{x} has out-degree ≤ θ, so its underlying graph has chromatic number ≤ θ⁺ = κ. (Write B as a continuous increasing union of sets closed under arrows, each step adding at most θ points, and enumerate accordingly. Each point is then joined to at most θ earlier points, since earlier closed sets send no arrows out. Colour greedily.) Let e: B → κ be such a colouring. If x ≠ y and e(x) = e(y), then x ∉ D(r_y) and y ∉ D(r_x).

Assign to x ∈ B the tuple (K(r_x), m_x, I_x∩m_x, e(x)). There are at most κ·θ·2^θ·κ = κ tuples. Since χ(G[B]) > κ, some class C ⊂ B with a constant tuple (k, m, J, ε) has χ(G[C]) > κ.

**Claim.** If y<x are adjacent in G and both lie in C, then y_j^x = y_j^y for some j ∈ J.

*Proof.* Since K(r_x) = K(r_y), the conditions r_x and r_y are compatible. As p_m^x ⊂ r_x, the union q = p_m^x ∪ r_y is a good condition with q ≤ p_m^x. We have

- x ∉ D(q), because x ∉ D(p_m^x) and x ∉ D(r_y);
- y ∈ D(r_y) ⊂ D(q);
- q ⊩ ċ(y) = m;
- y ∈ B∩N⁻(x).

The answer at stage m for x was negative, so the last clause of (∗) must fail: y is H-adjacent, as decided by q, to y_j^x for some j ∈ I_x∩m = J. Now y_j^x ∈ D(p_m^x), so E at y_j^x is a subset of D(p_m^x) ⊂ D(r_x), and y ∉ D(r_x). Hence y is not in E at y_j^x, and therefore y_j^x ∈ E_y = Y_y. So y_j^x = y_i^y for some i ∈ I_y. Here r_x forces this point to have colour j and r_y forces it to have colour i. Since r_x and r_y are compatible, i = j. ∎

### 6. Conclusion

By the claim, the edges of G[C] are covered by the graphs G_j (j ∈ J), where G_j consists of the edges {y,x} of G[C] with y_j^x = y_j^y. Each edge of G_j lies inside one of the disjoint sets C_{j,z} = {x ∈ C : y_j^x = z}, where z ∈ B. Since y_j^x ∈ N⁻(x), we have C_{j,z} ⊂ B∩N⁺(z), which has chromatic number ≤ κ by step 3. So χ(G_j) ≤ κ for every j ∈ J. Taking the product of these colourings,

χ(G[C]) ≤ κ^{|J|} ≤ κ^θ = κ

(if J = ∅, then G[C] has no edges). This contradicts χ(G[C]) > κ. Hence χ(H) > θ, and so χ(H) = κ. ∎

## Where the hypotheses are used

- **No infinite clique** is used only in step 3. The proof works for any G containing a set B as in step 3.
- **|N⁻(x)| ≤ κ** is used only so that θ generic bits can code any ≤ θ-subset of N⁻(x). With larger in-degrees the analogous forcing can collapse cardinals. The hypothesis can be weakened to: G has a subgraph satisfying (1)–(3). Whether every graph of sufficiently large chromatic number has such a subgraph is an interpolation question that is not answered here.

## Cited facts

- Δ-system lemma, and the closure and chain condition of Fn(I,2,κ): K. Kunen, *Set Theory* (1980), Chapter II §1 and Chapter VII §6.
- Step 2 is the argument of R. Engelking and M. Karłowicz, *Some theorems of set theory and their topological consequences*, Fund. Math. 57 (1965). A full proof is given above.

No computation is used. The proof has not been independently refereed. Novelty was judged only against `prior_art.md`; no literature search was made in this session.
