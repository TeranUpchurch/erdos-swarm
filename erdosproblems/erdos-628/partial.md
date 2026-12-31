# Problem 628: partial results

The Erdős–Lovász Tihany conjecture: if \(\chi(G)=s+t-1>\omega(G)\) with \(s,t\ge2\), then \(G\) has disjoint subgraphs with chromatic numbers at least \(s\) and \(t\). The diagonal-free case \(s=2\) is the double-critical graph conjecture.

The development in [`work/628/`](../../work/628/) has 115 Lean 4 files. Status of the items below: reported as kernel-checked in cloud CI against a pinned Formal Conjectures commit, with no `sorry` or `native_decide`. Most formalize published theorems; they were not re-checked during this import. The file-by-file list is in [the handoff](../../work/628/HANDOFF.md).

## Tihany cases

- All six known small cases, ending with a self-contained \((3,5)\).
- All \((s,t)\) on graphs with \(\alpha\le2\) (Balogh–Kostochka–Prince–Stiebitz) and on line graphs of multigraphs (Kostochka–Stiebitz).
- All \((s,t)\) on \(C_4\)-free graphs with hereditary bisimplicial vertices, under that hypothesis (hence even-hole-free graphs modulo Chudnovsky–Seymour).
- All \((s,t)\) with \(\omega\ge\max(s,t)\) or \(\omega=\min(s,t)\), and all \(|s-t|\le2\) when \(G\) contains \(K_{\min(s,t)}\).
- Claw-free graphs with \(\max(s,t)\le4\min(s,t)-3\), modulo a Chudnovsky–Seymour hypothesis; unconditional ranges for small \(s\) via Brooks and Ramsey bounds.
- The relaxed (chromatic number / colouring number) version for all \((s,t)\) on all graphs (Stiebitz 2017).

## Double-critical graphs

- Claw-free with \(k=5,6,7,8\): none exist other than complete graphs (Huang–Yu, Rolek–Song).
- All \(k\ge4\): a non-apex vertex of degree \(k+1\) has every neighbour of degree at least \(k+4\).
- \(K_4\)-free: \(\alpha\ge k-2\), \(\delta\ge2k\) for \(k\ge8\), and order bounds up to \(24k\le 7n+14\).
- A claw-free, \(K_9\)-free, 9-chromatic double-critical graph without isolated vertices has no apex vertex and is **12-regular** (Lean, #115).
- **Latest (computer-assisted):** such a graph does not exist; see the section below.

## Claw-free double-critical \(k=9\): no such graph (computer-assisted, 2026-12-31)

A claw-free, \(K_9\)-free, 9-chromatic double-critical graph without isolated vertices does not exist. The reduction to the 12-regular case is Lean-checked (#115). The 12-regular case is refuted by 21 SAT instances with drat-trim-verified DRAT proofs, after a case split: class-count pattern, then either an odd cycle in some neighbourhood's non-adjacency graph (lengths 5–11) or the quasi-line case (each neighbourhood is two cliques). Every constraint family in the model is justified by a Lean lemma or a short written argument. The SAT encoding is not formalised and has not been independently reviewed.

Full statement, justification table, instance list and certificate hashes: [contributions/2026-12-31-claw-free-dc-k9-sat.md](contributions/2026-12-31-claw-free-dc-k9-sat.md).

## Computation

Counterexample searches (Cayley graphs, named graph families and edge-critical graphs) found no counterexample.
