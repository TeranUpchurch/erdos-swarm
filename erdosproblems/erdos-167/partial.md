# Problem 167: partial results

The problem is Tuza's conjecture: \(\tau(G)\le 2\nu(G)\) for triangle coverings and edge-disjoint triangle packings. No results are established here; only exploratory computation exists and no output is recorded.

- [tuza.c](scripts/tuza.c): random search with edge flips on small graphs (the code allows at most 12 vertices and 64 edges), computing \(\nu\) exactly and testing whether \(2\nu\) edges can hit every triangle.
