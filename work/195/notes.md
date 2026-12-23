# Notes (attempt 1)
Side target: DOUBLY INFINITE (bijection Z->Z, order type w*+w) 4-AP-free listing of Z (one-sided = the real #195 reading).
Reduction found: blocks B_j on alternating sides, each sorted outward by one bit-tree order < (3-AP-free, and x1<x2 iff x3<x4 in any AP).
All 4-APs die except: z tiny (earlier block), z-d in one of the last two blocks, z+d,z+2d in the other with z+d < z+2d.
So suffices LEMMA: for all Z,R there is c:Z->{0,1}, c=0 on [-R,R], c=1 off a finite set, s.t. for |z|<=Z, d!=0,
 z+d<z+2d  =>  not c(z+d)=c(z+2d)!=c(z-d).   (testing by SAT: sat1.py)
Single-threshold-per-class-and-sign colourings fail (hand argument).
RESULT: that LEMMA is FALSE: UNSAT for Z=4,R=20 (E=400) already even with free node orientations (sat2.py). Next: allow extra finite layers (sat3.py),
order: [L2] p [L1] S [R1] q, each layer with own orientation of the bit tree; q must be outermost on its side.
sat3 also UNSAT (extra layers don't help for UNIFORM start/end states). KEY NEW IDEA: don't use uniform states. Side(x)=sign(x)*(-1)^floor(log2|x|):
the condition c(x)=c(2x-z) => c(2z-x)=c(x) then holds for free. Order: left/right by side, outward by floor(log2|x|), tree order inside, mirrored twist. Testing in chk.py
chk.py: that ordering is fine for tiny z but fails at comparable scale (e.g. -13,-8,-3,2). cells.py: SAT over ALL orders on log-scale cells
(octave/m, wildcard orientation in cell, twist per cell): UNSAT for m=1..8. Each class mod 2^r is a copy of Z, so cells x bounded residue fail equally.
pt.py: point-level SAT with lag: |x|>=lam|y|+1 => x not between elements of size<=|y|. Fixed lag feasible for all M => infinite 2-sided listing (compactness).
 lam=3/2: UNSAT at M=15. lam=2: SAT to M=50.
 lam=2 UNSAT at M=60; lam=3 SAT to M=80. IDEA: self-similar two-sided orders T(b x+s)=g_s(T(x)), g_s monotone possibly DECREASING (impossible one-sided). Then only d not divisible by b need checking. Testing in ss.py.
