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

## Consolidated findings (end of attempt 1). No result: all of this is SAT evidence or sketch, not proof.
CORRECTION: the cells.py and gen.py UNSATs above are misleading. They keep the + and - pieces of a scale in separate layers. weak.py allows merging.
Relation to #195: a one-sided 4-AP-free listing of Z gives a two-ended one (evens left in mirrored order, odds right; odd d alternates sides).
So two-ended impossible => k=4, while a two-ended construction is only a partial.
- Uniform blocks (all |x| in [N_j,N_(j+1)) on side (-1)^j, same bit-tree order inside): the only monotone 4-APs left are (z-d,z,z+d,z+2d), z in an
  earlier block, |d| within about |z| of a boundary N_j. Moving the strip [N,N+c) to the outside of its block cures that boundary, but then z in
  the strip sees (z,z+d,z+2d,z+3d) monotone at the next one.
- sat3.py, sat3b.py: switch from "all left" to "all right" is UNSAT for centre [-3,3] (R=15,E=60, up to 1+1+1 extra layers) and centre [-4,4]
  (R=20,E=180, up to 3+3+3 extra layers), each layer a tree order with free orientations. Applies in every residue class (each is a copy of Z).
- side(x)=sgn(x)(-1)^floor(log2|x|) has no bad AP with tiny z. Same (by hand) for ratio 3 with [1,1.6)3^k placed outside [1.6,3)3^k.
  The first fails when the four terms have comparable size (chk.py); the second was not tested as an explicit order.
- weak.py, weak2.py, w3.py, w4.py: weak orders of log-scale cells, tree order + twist per layer, ratios 2,3,4,5, several cut sets.
  The solutions printed are all essentially uniform, and with exact boundaries the needed lag grows with the range (about one switch fits).
- ss.py, ss2.py, ss3.py: self-similar T(bx+s)=g_s(T(x)), g_s monotone up or down. Base 2 UNSAT for all sign patterns at lags 4,8,16,30, failing at M=20,30,<=50,<=80.
  Bases 3-6 with all g_s decreasing UNSAT by M=30..60 at the lags 4-9 tried. Without a lag condition they are SAT, but the order type is then uncontrolled.
- pt.py unrestricted orders: lam=1.5 UNSAT (M=15), lam=2 UNSAT (M=60), lam=3 SAT at M=120; SAT at M=140 when antisymmetric under x->-x (s3.py),
  SAT at M=110 when also x->3x reverses order. M=170 (antisymmetric) and M=140 (with x->3x) hit the 100 s timeout, undecided.
  lam=3 solutions show sign-alternating blocks of ratio about 3 with the lower half of each block outermost.
- unif.py: centre [-3,3] or [-5,5], rest of [-15,15] all left: general orders can still send 16 right (SAT to M=100).
Untried: lam=3 at M>=250 with a leaner encoding; a proof that a uniform state cannot switch for arbitrary orders.

## Earlier working line
 lam=2 UNSAT at M=60; lam=3 SAT to M=80. IDEA: self-similar two-sided orders T(b x+s)=g_s(T(x)), g_s monotone possibly DECREASING (impossible one-sided). Then only d not divisible by b need checking. Testing in ss.py.
