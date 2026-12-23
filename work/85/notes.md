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
Also UNSAT single automorphisms (cycle length x number): 5x12+4 fixed, 15x4+4, 7x9+1, 7x8+8, 12x5+4.
Hand restriction for odd primes p | |Aut G|, G as in A3, F=fixed set, f=|F|: a moved vertex has <=1 fixed nbr, so
moved vertices induce min degree >=q-1 and f<=3q-3; fixed degrees = q mod p; sum_F (q-deg_F) <= q^2-f.
Hence p<q always. For q=8 this kills p=5,7 and leaves p=3 with f=7 (F=C7) or f=10 only.
sym.py on 3x19+7, 3x18+10 (28 s each) and one 4x15+4 run (50 s): TIMEOUT, undecided.
D8 semiregular at (64,8): TIMEOUT 600 s, undecided (Z4Z2, Q8, Z8 likewise undecided).
## A7. New candidate drop point: n=q^2+q+2 for EVERY prime power q (not only q=2^k)
f(q^2+q+1)=q+1 (polarity graph). Is m(q^2+q+2)>=q? Deleting from the next plane is far too costly when the prime-power
gap is >1, and adding one vertex to a polarity graph, or re-using the lines of a t-net after deleting t lines, fails by
counting. So a monotonicity proof must supply a new construction here; a drop here for infinitely many q disproves.
Small q: frob.py finds graphs with 2 fixed vertices + (q+1) orbits of Z_q, verified for q=3 (sym.py), 5 and 7, even with
a multiplier (q=7: k=2 with orbit cycles 1,1,3,3; k=-1 with 1,1,2,2,2). If this generalises it gives
f(q^2+q+2)>=f(q^2+q+1) for infinitely many q. q=11,13 with 12 s runs: undecided (11, k=2, 5,5: UNSAT).
q=9: `python sym.py 92 9 20 23x4` finds a verified 9-regular C4-free graph on 92 = 9^2+9+2 vertices (Z_23, 4 orbits).
q=11 (n=134): 67x2 UNSAT (21 s); `frob.py 11 3 5,5` glucose 240 s TIMEOUT; cadical variant had no working time limit and
was stopped at 15 min without an answer; k=3 with 1,1,1,1,1,5 was never run.
Caution: q=3 and q=7 are explained by q+1 being a prime power (delete two t-structures from the plane of order q+1);
q=5, 9 are sporadic evidence. Deletion from the plane of order q' = q+g, g>=2, seems to give only about q-1 or less.
Heuristic: for large q nothing known reaches min degree q at q^2+q+2, so the answer may well be NO, with drops there.
D here has average degree about 2q+1, so nonexistence is harder to prove than at q^2 (degree q-1).
Best next ideas: (i) decide q=11 at 134 with more group shapes (difference families with 4-8 orbits);
(ii) a stability theorem for min degree q on q^2+q+2 vertices (existing edge-stability needs far smaller deficits
than the ~q^2/2 here); (iii) finish order-8 semiregular and 3x19+7, 3x18+10 cases at (64,8).
groups2.py (enumerates 2-groups by central extensions) was written but never run; not needed after the order-16 result.
Status of attempt 1: no proof, no disproof, result none.
Polarity graph under Z_q: orbits O_a={(x,x^2+a)}, O_inf={slopes}, P; O_a~O_b iff -(a+b)=(diff)^2. Giving a second
fixed vertex the orbit O_a forces loss of (q-1)/2 edges per vertex of O_a, only affordable for q=3.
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
