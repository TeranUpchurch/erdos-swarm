> Recovered from the agent log because the save was blocked. Not refereed.

# Notes on Problem 62

## Attempt 1 (2026-12-23): partial result, see partial.md
**Proved.** If chi(G)=aleph_1 and H is finite with chi(H)>k, then G has a finite F with chi(F)>k and F -> H
(homomorphism). So two hosts share a 4-chromatic graph if ONE of them contains all finite blow-ups of some
4-chromatic graph; the other is arbitrary.
Method: generic psi: omega_1 -> H composed with a proper colouring pi: V -> omega_1, finite supports, and
Engelking-Karlowicz to make supports compatible. Using pi (not a generic map on V itself) is what makes it work
when |V| > continuum.

**Why it stops: injectivity.** Replace psi by a generic finite-condition INJECTION phi: V(G2) -> V(G1). A colour c(u)
given phi(u)=a has finite support in both V(G2) and V(G1), and that support can say "a' is already taken" for the
neighbours a' of a. One then needs an edge (u,a)-(v,a') of G2 x G1, same colour, with a' not in supp(u,a), a not in
supp(v,a'), and the same for u,v. For fixed u a good finite H_u in G1 exists, but it depends on u (aleph_1 choices,
not countably many), so u and v cannot be matched. On omega_1 x omega_1, finite supports built from a coherent
finite-to-one sequence e_a: a -> omega seem to kill most candidate edges (heuristic, not proved).

**Blow-ups are not automatic (sketch only, NOT checked in detail).** Under diamond, a ladder graph on omega_1 seems
constructible in which any two lower neighbours b,b' of a vertex have disjoint lower neighbourhoods. After thinning
the parts of a large blow-up to consecutive blocks, no blow-up C[2] of an odd cycle can occur. So such hosts are
outside partial.md, and are natural candidates for a counterexample.

**Sparse Komjath-Shelah classes K^{n,e} (definition only recalled, not verified).** Tried a joint construction for two
patterns e,f. The one-edge amalgamation at x shares {y < h_1(x)} in the e-view and {y < g_1(x)} in the f-view, and
these sets must be the same set of vertices. Letting e and f use common first and last coordinates does not fix it:
- 001011 and 010101 cannot be merged that way.
- The block order of the copies still differs between the two views.
No result. Next idea: joint structures in which the vertices in the difference of the two shared sets are separated
from x by the common shared part.
