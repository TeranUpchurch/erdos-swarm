# Notes, Problem 158
- Result (partial.md): liminf <= 2 sqrt((2g-1)/pi), i.e. 1.954 for g=2 (was 2.257). Method: Parseval for f vs f^2 - U/(1-z).
  Cannot reach 0: uses only r<=2g and the second moment, and gives 2/sqrt(pi) even for Sidon sets.
- Erdos block argument: A(x)>=c sqrt x forces average difference multiplicity >> log(X/N) for d<N, in A up to X.
  For g=2 this gives >> N log^2(X/N) quadruples a-a'=b-b' with difference <N, but up to ~X are allowed. No contradiction.
  Split by levels (a~2^i N, b~2^j N): about N quadruples demanded, N 2^{(i+j)/2} pairs available, so there is slack off i=j=0.
- Rigidity: B+T (B, T Sidon, generic) is B2[2], so one repeated local pattern is allowed. B+T+U has r=4 unordered, so exact
  multi-scale product structure is not. I could not turn this into a proof: the demands at small scales are sparse.
- Disproof by random set + deletion: at density c/sqrt x a constant proportion of sums are bad, so every large element lies
  in many bad sums. Deletion fails at exponent 1/2.
- Untried: using integrality of difference counts (Sum r_-(d)^2 >= piecewise linear interpolation of squares at the local
  mean) to lower the constant 1.954. Needs control of the profile of A when only the liminf is known. Still only a constant.
