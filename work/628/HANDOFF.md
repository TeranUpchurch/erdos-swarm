# Erdős Problem #628 — Multi-Agent Handoff & Engineering Guide

*Last updated: 2026-12-29*

## 1. Repository & Local Environment Paths
- **GitHub Repo:** `TeranUpchurch/erdos-swarm` (`main` = CircleCI-verified published proofs; `compute/tier2` = active development branch; `circleci-project-setup` = CircleCI trigger branch).
- **Local Repo Working Copy:** `C:\Users\teran\.gemini\antigravity\brain\b31096d3-a6bf-4714-a327-c9cbdc2d3b9d\scratch\erdos-swarm`
- **Local Lean 4 Verification Sandbox (`formal-conjectures` pinned commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`):**
  `C:\Users\teran\.gemini\antigravity\brain\b31096d3-a6bf-4714-a327-c9cbdc2d3b9d\scratch\fc_verify`
- **CircleCI Project:** `circleci/S2gXhMJN6LcVoUaHLs19iK/erdos` (uses `resource_class: large`, ~4.5 min per 3–6 file batch).

## 2. Verification Workflow (15-Second Local + CircleCI Full `import Mathlib`)
1. **Local ~15-second verification (Windows MAX_PATH workaround):**
   Full `import Mathlib` hits Windows MAX_PATH on `Mathlib\FieldTheory\PurelyInseparable\Basic.ir`. Keep `import Mathlib` in the actual `work/628/*.lean` file (for CircleCI Linux verification) and test locally by replacing `^import Mathlib$` with targeted `Mathlib.*` imports in `fc_verify\tmp_check2.lean` (UTF-8 without BOM):
   ```powershell
   $imports = @"
   import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
   import Mathlib.Combinatorics.SimpleGraph.Clique
   import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
   import Mathlib.Data.Finset.Card
   import Mathlib.Data.Fintype.Card
   import Mathlib.Data.Fintype.BigOperators
   import Mathlib.Data.Finset.Max
   import Mathlib.Algebra.Order.BigOperators.Group.Finset
   import Mathlib.Tactic.FinCases
   import Mathlib.Tactic.Ring
   import Mathlib.Tactic.IntervalCases
   import Mathlib.Tactic.WLOG
   import Mathlib.Data.Fin.VecNotation
   "@
   $body = (Get-Content -Raw -Encoding UTF8 $src) -replace '(?m)^import Mathlib\s*$', $imports
   [System.IO.File]::WriteAllText("$fc\tmp_check2.lean", $body, (New-Object System.Text.UTF8Encoding $false))
   cd $fc; lake env lean tmp_check2.lean
   ```
2. **Forbidden-word pre-check:** Ensure zero occurrences of `\b(sorry|native_decide|admit)\b` even in comments (CircleCI enforces this via `grep`).
3. **CircleCI batch verification:** Commit locally-verified files on `compute/tier2`, checkout `circleci-project-setup`, copy the files + update `.circleci/config.yml` (1 single `large` job looping over the batch), push `circleci-project-setup`, switch back to `compute/tier2`, and monitor via `gh api repos/TeranUpchurch/erdos-swarm/commits/<SHA>/status --jq '.state'`.
4. **Publish to `main`:** Once CircleCI returns `success`, checkout `main`, `git checkout compute/tier2 -- work/628/<files>`, commit, push `main`, and return to `compute/tier2`.

## 3. Current Status Snapshot
- **78/78 Lean 4 files published & CircleCI-verified on `main`** (CI `d022097` ✅).
- **File #79 locally verified & running on CircleCI:**
  - `work/628/Erdos628_dc_all_k_deg_kp2_structure.lean` (all-`k` `deg(u) = k + 2` structure: `non_deg ∈ {0, 2, 3}`, `2|A| + 11 ≤ 2k`, `non_deg ≤ |N(v) ∩ B(u)|`)
- **Counterexample Hunters:** `scripts/erdos628_counterexample_hunter.cpp`, `v2`, and `erdos628_critical_hunter.cpp` tested 49,362 non-circulant Cayley graphs (`Z_a × Z_b`, `D_m`) + Paley/Schläfli/Kneser/strong-product + 403 genuine `6,7,8`-edge-critical `K_r`-free graphs (`k = 6` DC, `(4, 4)`, `(3, 6)`): 0 counterexamples.
- **Scope Rules:** Do NOT touch Claude Code's problems (`#901`, `#195`, `#64`, `#810`, `#848`, `#468`, `#1146`). Do NOT submit duplicate OMA PRs (`k = 4` and `k = 5` double-critical are already merged upstream).

## 4. Open High-Value Research Angles (Grand-Proof Roadmap)
1. **Close `(3, 5)` Completely (`ω = 4` is the ONLY remaining case!):**
   - Already closed: `ω ∈ {2, 3, 5, 6}` for all `(3, b)`.
   - At `ω = 4`: we have `|F(Q)| ≥ 16` (4-petal flower), `χ(G - F(Q)) ∈ {3, 4}`, `n ≥ 19`, `deg(v) ≥ 12` on triangles, unique `4`-coloring of `F(Q)` outside any odd cycle, `b`-critical & `(b + 1)`-critical complement tightness (triangle-free edges in `G - H`), petal containment in `H`, and no bisimplicial vertex of degree `≥ 7`.
   - Closing `ω = 4` completes **all 6 known cases** of Erdős–Lovász Tihany (`(2,2), (2,3), (2,4), (3,3), (3,4), (3,5)`) in Lean 4.
2. **Close `k = 8` Claw-Free Double-Critical (Rolek–Song 2017):**
   - `k = 5, 6, 7` are 100% closed (`main`). At `k = 8`, we proved unconditionally NO apex vertex, `deg(u) ∈ {9, 10}` for all `u`, `deg(u) = 9 ⇒ G[N(u)] ≅ K_9 - C_9` or `K_1 + (K_8 - C_8)`, no two adjacent `K_9 - C_9` vertices, `N(w) ∩ B(u)` is a clique of size `0` or `≥ 2`, and true-twin `K_1 + (K_8 - C_8)` neighbors have `deg(w) = 10` (induced `C_4` in complement). Next: eliminate the remaining `deg = 9` / `10`-regular claw-free configurations to close `k = 8` claw-free completely!
3. **General-`k` Double-Critical (`k ≥ 6`, `R1.H1.R1.H3`):**
   - `K_4`-free branch (`ω = 3`): we proved `δ(G) ≥ 2k - 2` and `n ≥ 2k + 2` (`δ ≥ 10, n ≥ 14` at `k = 6`). Next: push Andrásfai–Erdős–Sós / neighborhood chromatic gap to eliminate `ω = 3` at `k = 6` (`ω(G) ≥ 4` unconditionally).
   - `ω = k - 2` branch (`R1.H1.R1.H3.R1.H1`): we proved `δ(G - Q) ≥ 4`, diamond `K_4^-` in `G - Q`, and at `k = 6`, `δ(G - Q) ≥ 5` & `n ≥ 11`. Next: push `G - Q` chromaticity (`χ(G - Q) ≥ 4`?) and Kempe-chain interaction with `Q`.
   - `k = 6, δ = 8` branch: we proved `G[N(u)]` has no local apex, every `w ∈ N(u)` has `≥ 2` neighbors in `B(u)` (`e(N(u), B(u)) ≥ 16`), every `3`-coloring of `G[N(u)]` has color profile `(3, 3, 2)`. Next: formalize `no_adj_8_8` purely algebraically in Lean 4 (matching our File #46 `dc_k7_no_adj_deg8`).
