# Problem 938: partial results

The problem asks whether there are only finitely many three-term arithmetic progressions of consecutive powerful numbers. No results of our own exist; only triage was done. The following are observations from the triage, unverified.

- A scaling family \(\lambda\cdot(a,a+e,a+2e)\) has only finitely many consecutive members, since \(\lambda e^2\ge 9(a+2e)\) rules consecutiveness out. So infinitely many examples would need infinitely many primitive families, each free of intruding powerful numbers on intervals of length about \(\varepsilon\sqrt N\).
- Since abc gives common difference \(d\gg N^{1/2-\varepsilon}\), \(d\) is unbounded and congruence arguments cannot certify the gaps.
- Certifying that no \(u^2v^3\) lies in such a window is a Diophantine approximation statement with no known method.

Status: heuristic assessment, not a theorem.
