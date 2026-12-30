# Erdős Problem #628 — Multi-Agent Handoff & Engineering Guide

*Last updated: 2026-12-30*

## 1. Repository & Local Environment Paths
- **GitHub Repo:** `TeranUpchurch/erdos-swarm` (`main` = CircleCI-verified published proofs; `compute/tier2` = active development branch; `circleci-project-setup` = CircleCI trigger branch).
- **Local Repo Working Copy:** `C:\Users\teran\.gemini\antigravity\brain\b31096d3-a6bf-4714-a327-c9cbdc2d3b9d\scratch\erdos-swarm`
- **Local Lean 4 Verification Sandbox (`formal-conjectures` pinned commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`):**
  `C:\Users\teran\.gemini\antigravity\brain\b31096d3-a6bf-4714-a327-c9cbdc2d3b9d\scratch\fc_verify`
- **CircleCI Project:** `circleci/S2gXhMJN6LcVoUaHLs19iK/erdos` (uses `resource_class: large`, ~4.5 min per 3–6 file batch).

## 2. Cloud-First Verification Workflow (GitHub Actions / CircleCI + Local Fallback)
1. **Primary (Cloud, full `import Mathlib`):**
   - **GitHub Actions on-demand verifier** (`.github/workflows/lean-verify-628-batch.yml`, registered on `main`):
     `gh workflow run -R TeranUpchurch/erdos-swarm lean-verify-628-batch.yml --ref compute/tier2 -f "files=<space-separated filenames>"`
     (Note: old `.github/workflows/lean-verify-628.yml` is now `workflow_dispatch`-only so it does not waste minutes on pushes. Also note GitHub Free shares 20 concurrent runner slots across all repos on the account — e.g. `TeranUpchurch/cnf-bench` matrix runs can briefly queue jobs.)
   - **CircleCI** (`circleci/S2gXhMJN6LcVoUaHLs19iK/erdos`, `circleci-project-setup`, `resource_class: large`, must be UTF-8 without BOM + LF-only).
2. **Local targeted-import fallback (Windows MAX_PATH workaround):**
   Only when cloud runners are unavailable or for rapid error fixing. Full `import Mathlib` hits Windows MAX_PATH on `Mathlib\FieldTheory\PurelyInseparable\Basic.ir`. Keep `import Mathlib` in the actual `work/628/*.lean` file and test locally by replacing `^import Mathlib$` with targeted `Mathlib.*` imports in `fc_verify\tmp_check2.lean` (UTF-8 without BOM):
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
- **90/90 Lean 4 files published & cloud kernel-verified GREEN on `main`** (latest CI: GHA `52696952520` ✅ for #90; GHA `52695883317` ✅ for #85, #87, #88, #89):
  - #90 `Erdos628_tihany_even_hole_free_omega_ap1_and_3_5_complete.lean` (even-hole-free Tihany `ω = a + 1` & complete `(3, 5)`)
  - #85 `Erdos628_tihany_3_5_omega4_order_ge_21.lean` (`(3, 5)` `ω = 4`, **`n ≥ 21`**)
  - #87 `Erdos628_dc_K4_free_k6_deg11_is_4regular_and_n18.lean` (11-vertex triangle-free `δ ≥ 4` non-bipartite `3`-col no-dom ⇒ `4`-regular)
  - #88 `Erdos628_tf11_delta4_3col_and_k6_n20.lean` (11-vertex TF `δ ≥ 4` `3`-colorable; `K_4`-free `k = 6` **`n ≥ 20`**)
  - #89 `Erdos628_dc_K4_free_all_k_n_ge_3delta_div_2_add_2.lean` (`K_4`-free **`n ≥ ⌊3δ/2⌋ + 2`**; `k = 7`: `n ≥ 21`; `k = 8`: `n ≥ 26`; **all `k ≥ 8`: `n ≥ 3k + 2`**)
  - Previously GREEN on GHA `52690219888`: #81–#84 & #86.
- **Counterexample Hunters:** `scripts/erdos628_counterexample_hunter.cpp`, `v2`, and `erdos628_critical_hunter.cpp` tested 49,362 non-circulant Cayley graphs (`Z_a × Z_b`, `D_m`) + Paley/Schläfli/Kneser/strong-product + 403 genuine `6,7,8`-edge-critical `K_r`-free graphs (`k = 6` DC, `(4, 4)`, `(3, 6)`): 0 counterexamples.
- **Scope Rules:** Do NOT touch Claude Code's problems (`#901`, `#195`, `#64`, `#810`, `#848`, `#468`, `#1146`). Do NOT submit duplicate OMA PRs (`k = 4` and `k = 5` double-critical are already merged upstream).

## 4. Open High-Value Research Angles (Grand-Proof Roadmap)
1. **Close `(3, 5)` Completely (`ω = 4` is the ONLY remaining case!):**
   - Already closed: `ω ∈ {2, 3, 5, 6}` for all `(3, b)`.
   - At `ω = 4`: we have `|F(Q)| ≥ 16`, `χ(G - F(Q)) ∈ {3, 4}`, **`n ≥ 21`**, `deg(v) ≥ 12` on triangles, unique `4`-coloring of `F(Q)`, `b`-critical & `(b + 1)`-critical complement tightness (triangle-free edges in `G - H`, double-critical edges in `H`), odd-cycle color saturation & Kempe chains, flower + odd-cycle dichotomy, `G - F(Q) ∉ {K_3, C_5, K_4, diamond, paw, K_3 ⊔ {w}}`, and **100% closed for even-hole-free graphs** (File #90, GHA `52696952520` ✅).
   - Closing `ω = 4` completes **all 6 known cases** of Erdős–Lovász Tihany (`(2,2), (2,3), (2,4), (3,3), (3,4), (3,5)`) in Lean 4.
2. **Close `k = 8` Claw-Free Double-Critical (Rolek–Song 2017):**
   - `k = 5, 6, 7` are 100% closed (`main`). At `k = 8`, we proved unconditionally NO apex vertex, `deg(u) ∈ {9, 10}`, `ω(G) ∈ {5, 6}` (via `R(3, 4) = 9`), `n ≥ 17` (`3δ + 6 ≤ 2n`), `deg = 9 ⇒ K_9 - C_9` or `K_1 + (K_8 - C_8)`, no two adjacent degree-`(k+1)` non-apex vertices (all `k ≥ 4`), `deg = 10` equitable `5`-coloring & no local apex (`non_deg ∈ {2, 3}`), `N(w) ∩ B(u)` is a clique, and true-twin `K_1 + (K_8 - C_8)` neighbors have `deg(w) = 10`.
   - Next: prove Rolek–Song's `deg(u) = t + 1` not adjacent to `t + 2` (eliminating `deg = 9` completely) and rule out `10`-regular claw-free `8`-chromatic double-critical graphs.
3. **General-`k` Double-Critical (`k ≥ 6`, `R1.H1.R1.H3`):**
   - `K_4`-free branch (`ω = 3`): we proved Andrásfai–Erdős–Sós (1974), `α(G) ≥ k - 2` (all `k ≥ 4`), AES equality stability (`C_5[r]` has false twins), **`δ(G) ≥ 11` & `n ≥ 20` at `k = 6`** (`n ≥ 21` at `deg = 11`), **`δ(G) ≥ 13` & `n ≥ 21` at `k = 7`**, **`δ(G) ≥ 2k` & `n ≥ 3k + 2` for ALL `k ≥ 8`** (`n ≥ 26` at `k = 8`), via general **`n ≥ ⌊3δ/2⌋ + 2`** for all `δ ≥ 12`.
   - `ω = k - 2` branch (`R1.H1.R1.H3.R1.H1`): we proved `δ(G - Q) ≥ 4` (`≥ 5` at `k = 6`), `|N(q₁) ∩ N(q₂) ∩ Qᶜ| ≥ 2`, `2(k - 2)(k - 3) ≤ ∑_{z ∉ Q} d_Q(z)(d_Q(z) - 1) ≤ (k - 4) e(Q, Qᶜ)`, unique `(k - 3)`-coloring of `Q`-petals inside `N(q₀)`, and no neighbor of `q₀` hits all `k - 3` petals.
   - `k = 6, δ = 8` branch: `non_deg ∈ {2, 3}`, no local apex, unique `(3, 3, 2)` color profile, `|N(w) ∩ B(u)| ≥ non_deg_{N(u)}(w) ≥ 2`. Next: formalize `no_adj_8_8` purely algebraically in Lean 4.
