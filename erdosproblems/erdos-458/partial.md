# Problem 458: partial results

The conjecture is \(\mathrm{lcm}(1,\dots,p_{k+1}-1) < p_k\,\mathrm{lcm}(1,\dots,p_k)\). No results are established here; only exploratory computation exists and no output is recorded.

- [sweep.c](scripts/sweep.c): lists all prime powers \(q^e\le N\) with \(e\ge2\), groups them by the preceding prime \(p\), and reports a counterexample if the product of the bases in one prime gap is at least \(p\).
