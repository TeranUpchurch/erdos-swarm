# Problem 931: partial results

The `exists_prime` variant asks: if two blocks of consecutive integers \((n_1+1..n_1+k_1)\) and \((n_2+1..n_2+k_2)\), with \(3\le k_2\le k_1\) and \(n_2\ge n_1+k_1\), have the same set of prime factors, must there be a prime between \(n_1\) and \(n_2\)? Only exploratory computation exists. No counterexample is recorded and no search bound is certified.

## Reductions noted in the script comments

Status: stated in the sources without written proofs.

- If there is no prime in \([n_1,n_2]\), then everything from \(n_1\) to \(n_2+k_2\) is composite, so both blocks lie strictly inside one prime gap.
- Every term of both blocks is then \(g\)-smooth, where \(g\) is the length of that gap, so the blocks lie in runs of consecutive smooth integers.

## Programs

- [s931.py](scripts/s931.py): direct search inside prime gaps up to \(N\).
- [smoothruns.c](scripts/smoothruns.c): sieves for runs of at least three consecutive \(Y\)-smooth integers (the comment states exactness for upper limit at most \(10^{13}\) and \(Y\ge700\)).
- [cluster.py](scripts/cluster.py): checks candidate blocks taken from those runs, with \(Y=700\).
- [pairs.txt](scripts/pairs.txt): an unlabelled data file of number quadruples; its meaning is not documented.

The triage notes say the counterexample search was started (to \(3\times10^6\)) and not finished.
