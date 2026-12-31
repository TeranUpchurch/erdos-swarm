# Prior art for Erdős Problem 85

## verdict
open

## evidence
- No source I read claims to prove or disprove f(n+1) >= f(n) for all large n. Every source that addresses the full question calls it open. The status.json leads I read are partial results.
- A single drop is claimed: f(48)=8, f(49)=7, f(50)=8 (Walters and AI co-authors, https://zenodo.org/records/23519149; Jain, https://zenodo.org/records/24956156; independent check at https://hexagonmath.org/2611.00091v1). This refutes monotonicity for all n, not eventual monotonicity. The Walters record says one drop is compatible with either answer.
- Yi Yu (https://zenodo.org/records/24699877, /24702057, /24738808): f is constant or non-decreasing on windows below q^2-q+2 for q a power of 2 (the constant intervals need q=s^2). Each preprint says the full problem remains open. They are AI-generated and not peer reviewed.
- Davis with Codex (https://itsdavis.com/solved-conjectures/results/erdos-85-four-cycle-threshold/): rigidity and classification results for extensions of the q^2-1 construction. The page says eventual monotonicity is open.
- zach7036 (https://github.com/zach7036/c4-star-ramsey/blob/main/R_C4_K1_51.md): finite values and bounds only; monotonicity is not discussed. Gonzalez-Nicolas Notario claims f(60)=8 (seen in the Zenodo listing) and says it does not solve the problem.
- lefttosolve2 pull requests are Lean reductions, not a solution. PR 332536 says 'H3 remains open' (https://github.com/lefttosolve2/open-math-agents/pull/332536). PR 299661 reduces one branch to two hypotheses it calls open. This is automated public work on the problem. I saw no reservation, but it may overlap a run here.
- Zenodo search for 'Erdos' and 'Problem 85', newest first, showed nothing later than 2026-12-22 and no full solution. Botnet (https://botnet.com/topics/051930e7-5f51-4a97-aa81-28eb7d4722ea) reports zero active claims and leaves eventual monotonicity unresolved.

## not checked
- erdosproblems.com and its comments (excluded by robots.txt).
- The full PDFs of the Walters, Yu and Jain preprints; I read abstracts or record pages only. So I don't know Walters' 'stated rival' to A-REG or what is known there about q=8.
- I did not verify any claimed theorem, computation or Lean build.
- Most lefttosolve2 pull requests, including what H3 states. I also did not open F:\lefttosolve to see whether it overlaps them.
- The lean-genius issue 43623 and PR 43624 (seen only in search results), the solved-conjectures issues, the Jain 2026-12-13 collection, the Palomar entry and the JSP and formal-conjectures items (titles only).
- The symmetric-configuration (v_k) literature and cage tables on whether a (64_8) configuration or an 8-regular C4-free graph on 64 vertices is already settled. My two searches found nothing.
- Whether the Cayley-graph search in the attack has already been done.

## known results
- f(n) is one more than the largest minimum degree of a C4-free graph on n vertices. It is equivalent to the Ramsey numbers R(C4,K_{1,m}).
- Parsons and later work give exact values near q^2 and q^2+q for prime powers q. For even q, R(C4,K_{1,q^2-2}) = q^2+q-1 (Wu et al.), so a C4-free graph with minimum degree q exists on q^2+q-2 vertices.
- For q=2^k there is a q-regular C4-free graph on q^2-1 vertices, so f(q^2-1) >= q+1.
- Boza (arXiv:2409.12770) settles R(C4,K_{1,n}) for n <= 37.
- Claimed drop at 49. Claimed values f(46)=7 and f(60)=8.
- Claimed plateaus: f(n)=q for n up to q^2-q+2, on windows whose left end depends on the parity of k, for q=2^k with k>=2 (Yu).
- Lean-checked implication (Walters et al.), called A-REG: if for no k>=3 there is a C4-free 2^k-regular graph on 4^k vertices, the answer to Problem 85 is NO. The q=4 analogue is false, since such a graph exists on 16 vertices.
- Davis claims: for even q, each component of the graph of pairs with no common neighbour in a q-regular C4-free graph on q^2 vertices has at least 2q vertices.
- Furedi and He-Ma-Yang: extremal and stability theorems embedding near-extremal C4-free graphs in polarity graphs for even q.

## failed approaches
- Deleting vertices from polarity graphs gives only windows of monotonicity below q^2, q^2+q and similar points, not all large n.
- The window ending at q^2-q+2 cannot be extended uniformly, since f(15)=5 (Yu).
- A q^2-vertex witness cannot be made from the q^2-1 construction by adding one vertex and deleting old edges, since it would have to be q-regular (Botnet post). Davis claims any such witness must be far from that construction.
- One drop, like the one at 49 from the Hoffman-Singleton graph, does not give infinitely many. That needs an infinite family.
- Edge-count bounds (Furedi type) do not exclude the minimum-degree witnesses needed at q^2.
- Stability and embedding theorems apply only very close to the extremal edge number. A q-regular graph on q^2 vertices appears to lie well outside that range (my estimate).

## tractability
2

## attack
A disproof looks like the more plausible target. It is enough to show that for infinitely many k, with q=2^k, there is no C4-free graph with minimum degree q on q^2 vertices, because witnesses exist at q^2-1. A quick count of my own shows such a graph must be q-regular when q is even: a vertex of degree q+1 or more forces more than q^2 vertices. A proof of monotonicity would need witnesses at every large order, which looks far harder.

1. **Spectral and modular obstruction.** For such a graph, A^2 = (q-1)I + J - D, where D is the (q-1)-regular graph of pairs with no common neighbour, and A commutes with D. Use trace(A)=0, integrality of eigenvalue multiplicities, and the rank or Smith normal form of this identity over F_2 and the 2-adics. The same method with 2-regular D is what zach7036 used for degree 8 on 59 vertices. Obstacle: here D has degree q-1, so its spectrum is uncontrolled. Davis's bound that components have at least 2q vertices excludes the easy case D = qK_q but does not classify D.

2. **Design embedding.** Treat the neighbourhoods as a symmetric (q^2)_q configuration with a polarity that has no absolute points. Try to force D, or a large part of it, into parallel classes, embed the structure in a projective plane of order q, and contradict the fact that a polarity there has absolute points. Obstacle: the deficiency q-1 is as large as the line size, beyond the usual Metsch-type embedding theorems, and non-embeddable configurations may exist.

3. **Unconventional: search for the counter-object among group graphs.** Run an exhaustive search for inverse-closed 8-element sets S in all 267 groups of order 64 with Cayley(G,S) C4-free. Also try twisted sum graphs x~y iff sigma(x)y lies in S. Then try degree 16 on order 256, using SAT with a prescribed automorphism group for the non-Cayley cases. Nonabelian groups are needed, since abelian Cayley graphs of this degree contain C4s. A hit refutes A-REG at that q, and a uniform family would give f(q^2)=q+1 and remove the main route to a disproof. It is cheap, but a miss proves nothing asymptotically, and a single hit does not decide the problem.
