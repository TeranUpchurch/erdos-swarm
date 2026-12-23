# Notes on 1175

Status: full problem open. `partial.md` has a consistency theorem (positive, K_omega-free graphs, chi = |G| = theta^++).
Notation: "G is theta-bad" = every triangle-free subgraph has chi <= theta.

## Useful facts (all short proofs)
- Land's graph: injective sequences s: alpha -> theta, alpha < theta^+, edge = end-extension. Label the edge s < t by t(|s|).
  Given H triangle-free, colour t by the least label of a lower H-neighbour. Same colour on an H-edge t < t' gives a common
  lower neighbour, so a triangle. Injective labels mean in-degree <= theta, so chi <= theta^+. Cannot go higher as is.
- G theta-bad and chi(N^-(x)) <= mu (>= theta) for all x  =>  chi(G) <= 2^mu. (Edge labels = colours in N^-(x); each class triangle-free.)
  So a bad graph with huge chi has lower neighbourhoods of huge chi, and unbounded finite cliques.
- Homomorphic version is TRUE in ZFC and easy: the arc graph (z,y)~(y,x), z<y<x, is triangle-free, maps homomorphically to G,
  and has chi > theta if chi(G) > 2^theta. So large blow-ups (each vertex replaced by many twins) are never theta-bad.
  All the difficulty is that x chooses only ONE set of lower neighbours.

## Attacks
1. ZFC counterexample, online form. Try to build bad G with a colouring rule F that colours H as it is revealed
   (Land's rule is of this kind). DEAD for chi > 2^theta if the colour of x depends only on the H-structure below x
   and |E_x| <= theta: let S_x = colours x can get robustly (avoiding any theta-sized set). Then x -> S_x together with a
   theta^+-colouring properly colours G, so chi(G) <= 2^theta. A counterexample with larger chi must use colourings of H that are
   not local/online.
2. ZFC positive by guessing. Want H triangle-free such that every H-independent set has chi_G <= mu. Tried Shelah's revised GCH as in
   Kojman's "Splitting families" work (nu many theta-sets D such that every large set contains one; x with D in N^-(x) assigned to
   subsets of D). Fails: the vertices assigned to D can all lie in a set of small chi_G, which the colouring of H treats separately.
   The guess has to succeed on every set of large chi, not just at some vertex.
3. Large cardinals. Strongly compact Lambda reduces chi(G) >= Lambda to subgraphs of size < Lambda with chi > mu, but nothing
   found forbids bad graphs of every size below Lambda. No contradiction from ultrapowers.
4. Levy collapse / generic embedding. Generic H (conditions = theta-sized pieces) looks right, but the quotient forcing is not
   theta^+-linked, so conditions for different vertices cannot be amalgamated. Also adding theta^+ many generic Cohen subsets
   may lower chi(G) (Engelking-Karlowicz), so reflection to small subgraphs of large chi was not obtained.
5. Cohen forcing Add(theta^+, nu). WORKS for in-degree <= theta^+, chi >= theta^++, no infinite clique: see partial.md.
   Obstruction with infinite cliques: the sets y_j^x share a common z with chi(N^+(z) cap B) > theta^+; repeating gives z_0, z_1, ...
   and the intersection of the sets B_n may have small chi at the limit. Splitting into cells by least popular z gives a tree of cells,
   each of small chi, and edges between incomparable cells of the same height are not controlled.

## Not examined
- Reaching exactly kappa by interpolation, for kappa a limit cardinal.
- A forcing for the negative answer at all lambda (nothing beyond the constraints above).

## Best next ideas
- Remove "no infinite clique" from partial.md (control the tree of cells in 5).
- Interpolation: is it consistent that every G with chi(G) >= lambda has a subgraph with chi >= theta^++ and in-degree <= theta^+?
  With the previous item this would give a consistent positive answer for kappa = theta^+.
- Negative side: force a bad graph with chi > 2^theta. By attack 1 the colourings of H must be non-local.
