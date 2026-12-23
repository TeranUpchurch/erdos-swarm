# Notes, Problem 85 (attempt 1)
Notation: m(n)=f(n)-1 = max min-degree of a C4-free graph on n vertices.

## A0. Parity lemma (easy, proved)
d odd, n odd, n<d^2 => m(n)<d. (Not d-regular by parity, so some degree >=d+1, and 1+(d+1)(d-1)<=n.)
So a d-regular C4-free graph, d odd, on n<=d^2-3 vertices gives a drop; infinitely many such give a disproof.
The known drop at 49 is the borderline n=d^2.
## A1. Planar constructions for A0: dead
d=q odd: delete S from a polarity graph of a plane of order q, everyone outside S loses exactly 1 =>
S = Baer subplane (n=q^2-sqrt q) or line(+point). All absolute points must lie in S; Baer's theorem
(>=q+1 absolute points; q odd: an oval if exactly q+1) forbids it.
## A2. Symmetric SAT search for the A-REG object (q-regular C4-free on q^2, q=8, n=64)
lift.py (semiregular groups), sym.py (one automorphism, any cycle type). SAT claims are solver output, no
independent proof check; encoding sanity: finds verified graphs at (16,4).
UNSAT at (64,8): E8 and all order-16 groups without E8 semiregular (Z16 Z8Z2 Z4Z4 D16 SD16 M16 Q16 Z4sZ4
Q8Z2 Pauli). So no semiregular group of order 16, in particular NO Cayley graph on any group of order 64.
Also no automorphism of cycle type 1+9*7, 1+21*3 (1+7*9 not possible by hand: see A3).
At (16,4) solutions admit Z8 semiregular but never V4.
## A3. Structure of G q-regular C4-free on q^2 (q even)
- fixed-point-free involution t: x and tx have no common neighbour (the unique one would be fixed), so x~D tx.
- hence E_q cannot act semiregularly: orbits would be D-cliques, D=qK_q, G extends to a projective plane with
  polarity having exactly 1 absolute point, against Baer.
- Variance: sum over nonincident (x,N(y)) of (e-1)^2 = q^2(q-1)(q-2)-tr D^3 (e=# D-nbrs of x in N(y)), i.e. exactly
  the number of missing triangles of D. Consistent with random-like D, so no spectral/counting contradiction: DEAD.
- linear characters / quotient counting for Cayley graphs: capacities q^2+q-1 vs q^2, no contradiction: DEAD.
## A4. Case n=d^2, d odd (needed at the 49-type drop)
max degree d+1; each v of degree d+1 has a unique common nbr with every vertex, N(v) perfectly matched, h=#such v odd.
Invariant space <1,1_H,A1_H> has char poly (x-d)(x^2-d)-h, other forced eigenvalues +-sqrt d in pairs. No contradiction.
## A5. Extending a graph by one vertex (proof direction)
Joining a new vertex to d/2 deleted edges needs their d endpoints pairwise without common nbr: a d-clique-like set in D;
nothing forces it when n is near d^2.
## A6. Windows for odd prime powers q
Deleting a secant line + pole and interior points gives only m(n)>=q-1 down to about q^2-1-q/2, while the upper bound
needs n<=q^2-q+1. Windows do not meet, no monotone window obtained.
