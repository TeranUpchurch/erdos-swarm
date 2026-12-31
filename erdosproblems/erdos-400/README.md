# Erdős #400: factorial excess for k factorials

**Claim:** active, team `desktop-erdos-search` (`coordination/claims/erdos-400.json`), from 2026-12-31.
**Status:** open. These are research notes, not a proof.

For fixed k ≥ 2, g_k(n) is the largest (a_1+⋯+a_k) − n over positive integers with a_1!⋯a_k! | n!. Erdős and Graham (1980, p. 77) asked:
1. Is Σ_{n≤x} g_k(n) ~ c_k x log x for some constant c_k?
2. Is there a constant c_k with g_k(n) = c_k log x + o(log x) for almost all n < x?

The second implies the first, using the pointwise bound g_k(n) ≤ (k−1)log₂n + O(log log n). Only the existence of c_k is asked, not its value.

## Known (checked 2026-12-31)
| Result | Source |
|---|---|
| k = 2 settled: c_2 = 1/log 2 for both questions (computer-assisted, Fourier entropy) | Cinna Davis and OpenAI Codex, [solved-conjectures](https://itsdavis.com/solved-conjectures/results/erdos-400-factorial-excess/) |
| Pointwise g_k(n) ≤ (k−1)log₂n + log₂log n + O_k(1); density-one lower bound (k−1)·3/log 12 | Eric Li, [arXiv:2606.23661](https://arxiv.org/abs/2606.23661) (also Sam Korsky) |
| Density-one lower bound (k−1)(3/log 12 + δ), with k−1 equal arguments | solved-conjectures `general.md` |
| Lower bound 1.26 + (k−2)·3/log 12 in density | Jacob Branch, [oakplank/mathematics](https://github.com/oakplank/mathematics/tree/8dd31629d838fb84831cf430c31e83dd02926c6c/erdos/400-factorial-excess) |

k ≥ 3 is open for both questions. The solved-conjectures claim (issue 1394) expired on 12 December. The Left to Solve agents have open batches on `erdos_400.parts.i/ii` subgoals, but nothing is claimed there.

## Files
- [notes.md](notes.md): the digit-sum reformulation, the heuristic that (k−1)/log 2 fails for k ≥ 9, the existence plan and its obstacles.
- [scripts/first_moment.py](scripts/first_moment.py): the heuristic count.
- [checkpoint.md](checkpoint.md): where to resume.
