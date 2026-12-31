# Digest of the two papers in this folder (read 2026-12-23)

Notation: f(r,p,t) here means k-uniform with r = k (the papers use r for uniformity and p for our r). Below, k is uniformity and p is the number of sets.

## Fon-Der-Flaass, Kostochka, Woodall, Discrete Math. 207 (1999) 277–284 (file 1-s2.0-S0012365X99001144-main.pdf)
- **Lower bound.** K_{7m-1}^{(4m)} has (7,2), so f(4m,7) >= 3m. K_{7m}^{(4m)} fails (7,2), via a blown-up Fano complement. The parity family (4m-subsets of a (7m+1)-set S meeting a fixed 4m-set X in an odd number of points) has (7,2) for m >= 10, and m >= 4 is claimed. Its tau is 3m+1. So p = 7 is the first p where complete hypergraphs are not exactly extremal, but only by +1, and the asymptotics are still 3/4.
- **Upper bound f(k,7) <= ceil(7k/8)** (Theorem 2). Write k = 8m+s.
  - **Lemma 1 ("good triple"):** if A1, A2, A3 have no common point, a12 <= 4m+s/2, max(a13, a23) <= 3m+s/2, and a13+a23 <= 5m+s, then (7,2) fails when tau > 7m+s. The proof builds A4..A7 avoiding chosen unions of pieces, so that every 2-cover of the triple misses one of them. **This is the same kind of argument as our Theorem C and Step 6 of Theorem F** (rows = sets avoided by query answers, with 4 queries for p = 7).
  - The main proof splits into 4 cases by which pairwise intersection sizes occur (in [2m, 3m+s/2], in (3m+s/2, 4m+s/2], in [m, 2m), or none of these). In each case it finds a good triple meeting Lemma 1. Case 4 is like our "close/distant" dichotomy: every pair meets in > 4m or < m points.
- **Not in the paper:** anything about p = 8 or 9, nu_p, or the fractional-matching formula.

## Kostochka, Combinatorica 22 (2002) 275–285 (file s004930200013.pdf)
- **Erdős's first problem in [EFKT 1992]:** prove or disprove h(k,p,t) >= (1-o(1)) f(k,p,t) + k as k -> infinity, where h(k,p,t) is the largest n for which K_n^{(k)} has (p,t). That says complete hypergraphs are asymptotically worst. **By our Theorem A, h(k,p,2) ~ k nu_p/(nu_p-1), so our conjecture c_p = 1/(nu_p-1) IS this Erdős question for t = 2.** Cite it that way. Kostochka writes that the paper supplies evidence for Erdős's view when t = 2.
- **Theorem 1:** for p < 0.01 k^{2/3}, f(k,p,2) <= (3*sqrt3/4) k/(sqrt p - o(sqrt p)), about 1.3k/sqrt(p). EFKT Theorem A gives k/sqrt(p) < f(k,p,2) <= 2k/(sqrt p - o(sqrt p)). So the constant is open within a factor of about 1.3 for large p.
- **Method (Theorem 2):** tau > g implies a subfamily of at most (27/16 + o(1))(k/g)^2 members with tau > 2. Tools:
  - **Lemma 2:** cover all pairs of a k-set by (k/g)^2(1+o(1)) sets of size g, using a blown-up projective plane of prime order q ~ k/g. This is the "rows" idea at scale.
  - **Lemmas 3–6:** if a subfamily with tau > g/3 has all pairwise, triple, 4-fold or 8-fold unions small (at most 61k/72, 31k/40, 3k/4 and k/2 respectively), finish with explicit queries. Then a final 12-fold-union argument.
  - **Closing remark:** the factor 27/16 can be improved slightly, but getting 1+o(1) "needs an additional idea". That is the asymptotic version of our problem.
- **Not in the paper:** exact c_p for any p >= 7, nu_p, or the r = 8, 9 values.

## What this means for our results
- **Theorem A** (f >= ceil(k/(nu_p-1)), with nu_p certified for p <= 9): the bound in terms of h is from EFKT 1992. Expressing h through the fractional matching number nu_p of intersecting families, with exact values at p = 8 and 9 (5/7 and 2/3), appears in neither paper. The 1992 paper itself is still unread.
- **Theorems C, D and F** (r = 9 light triples, forbidden windows) use the FKW 1999 "good triple plus queries" method, carried to p = 9. Neither paper has a p = 9 result.
- **For the upper bound at p = 9:** follow FKW's 4-case structure. Their Cases 1–3 find a good triple from a pair in a middle range. Case 4 (all pairs > k/2 or < k/8) is handled by a separate argument. Our Theorem F leaves exactly the middle window (k/3, 7k/12], so a 4-case split on that window in FKW style is the natural next step.

## zbMATH review of EFKT 1992 (relayed by the user)
It determines f(k,p,2) for p <= 6, f(k,t+1,t) and f(k,t+2,t), and proves f(k,p,t) = O(k p^{-1/t}) for fixed t. It mentions no nu_p formula.
