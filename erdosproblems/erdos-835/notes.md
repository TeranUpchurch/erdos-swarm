# Notes on 835

## December 30, 2026

- Certified no cyclic LSQS(14).
- Depth-2 cube splits for cyclic LSQS(20): all 112 cubes run returned unknown at 30 minutes; the run was cancelled. A new idea is needed.
- Symmetry breaking with BreakID gave no quick win. An enumerate-and-extend approach did not finish.
- No CI runs active at the last handoff; CircleCI builds were being cancelled or not starting (unresolved).
- Compute repository: `<separate-compute-repo>`.

## December 29, 2026

- Radius-2 and radius-3 ball SAT: the \(k=10\) runs timed out, so scaling of the local method is untested.
- Parity and 1-factorization route developed; single-slice tests at \(k=10\) never decide it.
- Switched briefly to #938, then resumed.

## December 28, 2026

- Started. Corrected early claim: UNSAT results for \(k=3,5,7,8\) concern already solved cases. The reported list of open cases "16, 112, 256, 268" below 500 is unreliable (retracted by its author).

## Dead ends

Hoffman and Johnson ratio bounds (exactly \(k+1\)), linear or \(\mathbb F_p\) shadow conditions, block intersection numbers, slice-only tests, the Latin square sign identity, monotonicity through induced sub-Johnson graphs, an odd-graph image test.

## Next steps

- New ideas for cyclic LSQS(20) or cyclic LS \(S(4,5,21)\); certify any UNSAT before claiming it.
- A hand proof of L1' and E for general \(k\).

More detail: [handoff](notes/HANDOFF_835.md) and [triage](../_triage/).
