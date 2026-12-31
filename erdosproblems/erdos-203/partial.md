# Problem 203: partial results

The question is whether some \(m\) makes \(2^k3^l m+1\) composite for all \(k,l\). No results are established here; only exploratory computation exists.

- [hsum.py](scripts/hsum.py): for primes \(p>3\) up to a bound, computes the order of the subgroup \(\langle 2,3\rangle\) of \((\mathbb Z/p)^*\) and sums its reciprocals, as a bound on the density a covering system could achieve. It also lists primes with subgroup order at most 200. No output is saved.
- [gh_counts.txt](scripts/gh_counts.txt) (two unlabelled columns) and [open190.txt](scripts/open190.txt) (a list of 190 problem numbers) appear to be data from the cross-problem survey; the files do not document them.
