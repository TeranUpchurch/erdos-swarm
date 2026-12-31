# Prior art for k(6,3) (read 2026-12-31)

Notation: a *free(q)* graph is an oriented graph with no transitive triangle and no independent q-set; k(q,3) = 1 + the largest order of a free(q) graph.

- **30 ≤ k(6,3) ≤ 31.**
  - MOAI-cloud, github.com/MOAI-cloud/Digraph-Ramsey-number.
  - Lower bound: a 29-vertex free(6) graph (`lower_bound/witness29.txt`, 142 arcs, degrees 8–10), re-verified here with `work/112/scripts/check_free.py`.
  - Upper bound: no free(6) graph on 31 vertices. Computer-assisted: catalogues from `ext`/`glue`, Stage A for degree 8, Stage B over the 153,623 free(5) graphs on 20 vertices with ≤ 70 arcs (112 thread-hours). The Lean formalisation takes the computation as hypotheses.
- **Useful lemmas (MOAI Lemmas 1–3, with IRW Lemma 3.3).**
  - N⁺(v) and N⁻(v) are independent, so out- and in-degree are ≤ 5 and total degree is ≤ 10.
  - Every arc between N⁺(v) and N⁻(v) points from N⁺(v) to N⁻(v).
  - The non-neighbourhood I(v) is free(5), so |I(v)| ≤ 22, and on 30 vertices every degree is ≥ 7.
  - If |S| = 5 for S = N⁺(v) or N⁻(v), then e(S, I(v)) ≥ 2|I(v)| − 10.
  - KMAX(4) = 14, KMAX(5) = 22, and Z₂₂ (connection set {1, 4, 10, 17}) is the unique free(5) graph on 22 vertices.
- **Schubr**, Zenodo 10.5281/zenodo.24784731 (3 Dec 2026), computer-assisted:
  - In a 30-vertex free(6) graph every degree is 9 or 10. Either the graph is 10-regular with in = out = 5, or it has ≥ 8 vertices of degree 10 and a positive even number of degree 9.
  - No Cayley graph of a group of order 30 works, and no one-vertex extension of MOAI's 2716 graphs on 29 vertices works.
  - Uses a catalogue of the 2197 free(5) graphs on 21 vertices.
- **Orden**, Zenodo 10.5281/zenodo.25437083 (v5, 19 Dec 2026):
  - k(n,3) ≤ n² − n + 1 for n ≥ 6, conditional on (H31) k(6,3) ≤ 31 and (H30) minimum degree ≥ 9 on 30 vertices.
  - Both were obtained twice by computer within that project; no outside proof checker has passed over the whole computation.
- **Ihringer–Rajendraprasad–Weinert**, Discrete Math. 2021 (arXiv:1707.09556): k(4,3) = 15, k(5,3) = 23.
- **Not yet read here:** Sergio's partial audit (erdosproblemaday.com/submission/brrrue) and jsanchezs/erdos-112 (Maxima.lean, symmetric-witness maxima).
