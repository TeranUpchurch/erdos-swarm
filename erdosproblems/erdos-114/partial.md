# Problem 114: partial results

The problem asks whether \(z^n-1\) maximizes the length of the lemniscate \(\{|p(z)|=1\}\) among monic polynomials of degree \(n\).

[oma-leaves](oma-leaves/) holds 96 Lean 4 reduction files and 66 leaf proof files from a reduction tree of `Erdos114.erdos_114`. A text search finds no `sorry` or `native_decide` in them. Status: formal drafts, not built or checked here. They import modules that are not stored in this folder, and the folder does not record which leaves of the tree remain open.

## Shape of the tree

- **Unit critical values.** Using the Eremenko–Hayman extremal lemmas, reduce to (H1) domination of every monic polynomial by one whose critical values all lie on the unit circle, and (H2) the bound for such polynomials with at least two distinct critical values. A single common critical value gives a translated pure power and is handled directly.
- **Degree split of H2**, following Teng Zhang's preprint: degrees 1 and 2 are vacuous (proved in the file); a circle-to-line transfer for \(n\ge28\); line deficit bounds for \(n\ge256\) and \(28\le n\le255\); and the small degrees \(3\le n\le27\).
- **Small degrees:** \(n=3\), \(n=4\), \(5\le n\le7\), \(8\le n\le27\).
- **Degrees 5 to 7:** a transfer plus normalized real-line inverse deficit bounds \(>9/10\), \(>73/100\), \(>367/500\) respectively.
- **Degrees 16 to 27:** finite-circle reduction with rational cell bounds checked by `norm_num`, leaving explicit geometric hypotheses.
- **Degrees 8 to 15:** reduction to three analytic statements about a length maximizer, with the finite diameter cover proved in the file.

These are reductions and sub-goals, not a proof of the problem.
