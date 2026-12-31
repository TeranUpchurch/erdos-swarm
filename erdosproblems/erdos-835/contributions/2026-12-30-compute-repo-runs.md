# Compute-repo SAT runs for #835 (archived 2026-12-30)

The #835 SAT benchmarks ran on GitHub Actions in a separate, neutrally named compute repository. Its generator scripts are already in [`../scripts/compute/`](../scripts/compute/). Its workflow and CircleCI configurations are now preserved, inactive, in [`../scripts/compute/ci/`](../scripts/compute/ci/) (workflow names `bench-a` … `bench-g`). This file records the final result lines of every finished run, read from the Actions logs, so nothing in that repository is needed to resume.

| Date (UTC) | Workflow | Instance | Result |
| --- | --- | --- | --- |
| 2026-12-29 04:02 | bench-b (`ball.yml`) | radius-ball instances | small checks SAT/UNSAT as expected; main instance ran the full 5.5 h limit without an answer |
| 2026-12-29 07:43 | bench-d (`par.yml`) | `two 10 3 4,4,2` | UNKNOWN after 5.5 h (CaDiCaL and Kissat) |
| 2026-12-30 06:46 | bench-f (`cert.yml`) | `cyc 14 x` (cyclic LSQS(14)) | **UNSAT, DRAT proof verified by drat-trim** (proof 25 MB, CNF hash `ea7dad42a3d3a98d`) |
| 2026-12-30 06:58 | bench-g (`sym.yml`) | `sym cyc 16 x`, `sym cyc 20 x`, `sym cyc 22 x` | UNKNOWN after 5 h each |
| 2026-12-30 07:33 | bench-d (`par.yml`) | `cg 17 4` | UNKNOWN after 5.5 h (CaDiCaL and Kissat) |
| 2026-12-30 07:33 | bench-g (`sym.yml`) | `sym cg 17 4` | UNKNOWN after 5 h |

Every bench-d run first passes sanity checks (`two 6 3 4,2` UNSAT, `two 6 3 6` SAT, `one 6 2 2,2` UNSAT, `one 6 2 4` SAT). The other runs (bench-a, bench-c, bench-e and some bench-d) were cancelled before giving a result.

**Takeaway:** the cyclic LSQS(14) nonexistence certificate (already in [`../notes/HANDOFF_835.md`](../notes/HANDOFF_835.md)) is the only definitive outcome. Every order-16 to order-22 cyclic or symmetric instance, and the order-17 Cayley-graph instance, is out of reach of plain CDCL at 5 h, so resuming needs stronger symmetry breaking or a structural argument, not longer runs.

No compute is running there; it has been idle since 2026-12-30 13:05 UTC. AI-assisted record of solver output, not an independently checked proof.
