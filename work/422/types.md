# Type calculus used by word.py (working note)

Classes r mod T. Q(n) on class r is one of
- C : constant K_r
- S : slowly growing, unbounded (slope small, or sublinear)
- F : n - const
- Fs: n - (slow unbounded)

R_r = set of residues mod T that Q(n) may take on class r. The parent n-Q(n-d) lies in class r-v, v in R_{r-d}.
If class r-d is C or S the parent is large; if F the parent is a fixed small index (its value w is free, part of the
initial condition); if Fs the parent is a slowly growing index.
word.py asks CP-SAT for a consistent assignment in which the nonconstant classes can cover all residues mod T
(necessary condition for a cofinite range; R_r is an over-approximation, so SAT answers must be simulated).
