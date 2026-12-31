# Prior art for Erdős Problem 628

## verdict
open in general; many special cases are known.

## references (as cited in the handoff)
- Brown–Jung (1969), \((3,3)\); Mozhan and Stiebitz (1987–1988), \((3,4)\), \((3,5)\).
- Balogh, Kostochka, Prince, Stiebitz (2009): \(\alpha\le2\) and quasi-line graphs.
- Kostochka–Stiebitz (2008): line graphs of multigraphs.
- Huang–Yu (2016) and Rolek–Song (2017): claw-free double-critical \(k\le8\); arXiv 1610.00636.
- Stiebitz (2017): relaxed Tihany; Schweser–Stiebitz, arXiv 1703.08502.
- Song, arXiv 2607.20376.
- Longbrake–Tariq: claw-free cases.
- Survey source also consulted: arXiv 1603.06964.
- [erdosproblems.com #628](https://www.erdosproblems.com/628)
- [Left to Solve](https://lefttosolve.com/p/Erdos628.erdos_628)

## 2026-12-31 check: claw-free double-critical \(k=9\)

Searches for the claw-free double-critical case with chromatic number 9 or more found no resolution. The literature stops at \(k\le8\):
- Rolek and Song, *Double-critical graph conjecture for claw-free graphs*, Discrete Math. 340 (2017) 1633–1638, [arXiv:1610.00636](https://arxiv.org/abs/1610.00636).
- Huang and Yu settled \(k=6\); see [arXiv:1604.05262](https://arxiv.org/abs/1604.05262).
- Song's [survey](https://sciences.ucf.edu/math/zxsong/wp-content/uploads/sites/13/2022/02/Survey_V1.pdf) lists the claw-free case as open beyond that.

The computer-assisted \(k=9\) result in [contributions/2026-12-31-claw-free-dc-k9-sat.md](contributions/2026-12-31-claw-free-dc-k9-sat.md) therefore appears new. A fuller search (Google Scholar, MathSciNet, recent arXiv listings) is still needed before any external claim.

## 2026-12-31: claimed disproof and claimed claw-free resolution (not yet checked here)

- **Claimed disproof of the general conjecture.** O. Okechukwu, *Universality of double-critical graphs: a disproof of the Erdős–Lovász conjecture*, Hexagon preprint 2612.10134 (Dec 2026); Lean sources at github.com/obinnaokechukwu/math-results, `results/double-critical-conjecture`, commit c02957b. It constructs connected noncomplete double-critical graphs for every k ≥ 10·2^100·3^95 + 1, which falsifies the (2, k−1) case of Erdős #628. The author reports 16 of 17 numbered results kernel-checked with standard axioms (headline `DoubleCritical.explicit96_main_counterexample`); a fresh Lake build was still pending, and the separate `Erdos628.lean` negation is not elaborated. It conflicts with the affirmative claim of Dharmarajan–Ramachandran (DMAA 2023). **Not independently built or reviewed here.**
- **Claimed claw-free resolution.** OpenAI Codex and C. Davis (26 Dec 2026), github.com/1337isnot1337/solved-conjectures, branch `research`, folder `research/erdos-628-antiprismatic`. It claims every claw-free G with χ > ω has a Tihany edge (equivalently, connected claw-free double-critical graphs are complete) and all prescribed splits s + t = χ + 1. The proof goes through Chudnovsky–Seymour structure (fuzzy antiprismatic / three-clique-cover strips). It is internally reviewed only, with no Lean. If correct, it subsumes the claw-free k = 9 result in `contributions/2026-12-31-claw-free-dc-k9-sat.md`, which would then be an independent machine-checked confirmation of one case.
- **Related, from their source list:**
  - Peng–Wu (Zenodo 10.5281/zenodo.25025160) give claw-free splits for t ≤ 4s − 3, the same range as our Lean #112.
  - Longbrake–Tariq (Disc. Math. 2025, arXiv 2406.15164) prove K_r-critical claw-free graphs complete for k ≤ 5r − 4.
  - Balogh–Kostochka–Prince–Stiebitz (2009): a double-critical claw-free counterexample is not quasi-line and has a triad. This is the case our `bip` option handles independently.
  - Rolek–Loeb–Song–Yu (announced 2019): α = 3 for any noncomplete double-critical claw-free graph.

### Sister-problem and related notes (read 2026-12-31, unverified)

- solved-conjectures `research/erdos-628-minimum-sets` (Codex–Davis, 27 Dec 2026):
  - `LOW-ORDER.md`, via Gallai's order theorem: a smallest double-critical counterexample has at least 2k vertices. At k = 10 that gives n ≥ 20, weaker than what our models already force.
  - `LOCAL.md`: if α(N(v)) ≤ 3 then χ(N(v)) ≤ s − 2 for an (s,t) counterexample with no s-clique. This is vacuous for s = 2.
  - Other notes there (DESCENT, PACKING, TRIPLE-COUNT, STABILITY-THREE) concern the no-clique (s ≥ 3) version.
- Other folders in the same `research` tree to check on a later pass: `erdos-917-six-critical`, `erdos-361-critical`, `erdos-gyarfas-claw-free-surfaces.md`. Sibling problems by topic (plasma-ai/erdos wiki, `graph_coloring`): #625–#632, #640, #736–#740, #944, #1032, #1091, #1092, #1104.
