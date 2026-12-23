# Notes on Erdős 1203 (attempt 1, 2026-12-23)

## Reformulation
F(n)->inf is the same as: for every M, once n is large there is some k with omega(n+k) >= M log k/loglog k.
- If k ~ n^c, the extremal order of omega gives a ratio of only O(1). So the useful k are those with k = n^{o(1)}.
- If k <= (log n)^A, a typical omega(n+k) ~ loglog n would already give a ratio of about logloglog n / A -> inf. But that needs a pointwise lower bound for omega somewhere in EVERY window of length (log n)^A. This is the short-interval obstacle. arXiv 2604.15042 shows infinitely many n with omega(n+k) <= C log k for all k. That is consistent with the claim, but it shows the scale is tight.
- CRT on the primes up to y, with primorial about K, gives the constant 1 exactly. Beating it means finding an element of a short AP (length about K^{1/2}, near n/P) with omega >= M log K/loglog K. This is the same problem one level down, so recursion gains nothing.

## Status
I found no new idea. The problem is equivalent to "every interval of length y (located anywhere, even near x >> y) contains an integer with omega >= M log y/loglog y". Improving the trivial CRT constant 1 to arbitrary M is exactly the open core. Dead: CRT/primorial (constant 1), density arguments (prior_art), and recursion on APs (self-similar).
