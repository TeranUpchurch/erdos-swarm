# Erdős Problem #628 — Multi-Agent Handoff & Engineering Guide

*Last updated: 2026-12-30*

## 1. Repository & Local Environment Paths
- **GitHub Repo:** `TeranUpchurch/erdos-swarm` (`main` = CircleCI-verified published proofs; `compute/tier2` = active development branch; `circleci-project-setup` = CircleCI trigger branch).
- **Local Repo Working Copy:** `C:\Users\teran\erdos-swarm-628` (Claude Code clone of `compute/tier2`; older Gemini copy: `C:\Users\teran\.gemini\antigravity\brain\b31096d3-a6bf-4714-a327-c9cbdc2d3b9d\scratch\erdos-swarm`)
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
2. **Forbidden-word pre-check:** Ensure zero occurrences of `\b(sorry|native_decide|admit)\b` even in comments (GHA/CircleCI enforces this via `grep`).
3. **Cloud batch verification:** Commit files on `compute/tier2`, push `origin/compute/tier2`, and dispatch `lean-verify-628-batch.yml` (pass basenames only — no `work/628/` prefix — in `files`). Note CircleCI `ad4ab35` is currently silent externally (check billing/credits at app.circleci.com).
4. **Publish to `main`:** Once GHA returns `PASS` for every file, checkout `main`, `git checkout compute/tier2 -- work/628/<files> work/628/README.md work/628/HANDOFF.md`, commit, push `main`, and return to `compute/tier2`.

## 3. Current Status Snapshot
- **111/111 Lean 4 files published & cloud kernel-verified GREEN on `main`** (latest CI: GHA `52772875864` ✅ for #111; GHA `52765319696` ✅ for #110; GHA `52761349228` ✅ for #109; GHA `52750134324` ✅ for #108; GHA `52748134829` ✅ for #107; GHA `52744986364` ✅ for #106; GHA `52743917017` ✅ for #105; GHA `52738492454` ✅ for #104; GHA `52736434943` ✅ for #103; GHA `52730027358` ✅ for #102; GHA `52726787525` ✅ for #101; GHA `52723276997` ✅ for #100; GHA `52718578704` ✅ for #99; GHA `52717020637` ✅ for #97, #98; GHA `52711232064` ✅ for #95, #96; GHA `52705541605` ✅ for #94; GHA `52702274839` ✅ for #93; GHA `52699477576` ✅ for #91, #92; GHA `52696952520` ✅ for #90; GHA `52695883317` ✅ for #85, #87–#89; GHA `52690219888` ✅ for #81–#84 & #86):
  - #111 `Erdos628_relaxed_tihany_stiebitz_all_s_t.lean` — **Stiebitz's relaxed Erdős–Lovász Tihany for ALL `(s, t)`, ALL graphs** (`relaxed_tihany`): `χ ≥ s+t−1 > ω` ⇒ disjoint `(χ ≥ s, col ≥ t)` or `(col ≥ s, χ ≥ t)`. The optimal-pair proof (Claims 1–4 of Stiebitz 2017) needs no Gallai trees or degeneracy theory, only greedy extension. Reusable: `ColN`, `Crit`, `exists_crit`, `crit_deg`, `GoodExt`, `goodExt_colN`, `colN_insert`, and the lexicographic `exists_opt`. This closes the low-vertex case left open in #105–#108.
  - #110 `Erdos628_claw_free_tihany_parity_ramsey_s_le_11.lean` — **claw-free Tihany from any Ramsey bound** (`tihany_claw_free_of_ramsey`: `R(3, s−1) ≤ b+1`, `b ≤ s+t−2`, `t ≤ 4s−3`). Greenwood–Gleason parity gives `R(3,6) ≤ 19`, `R(3,8) ≤ 33`, `R(3,10) ≤ 51`, and new cases `(7,13)`, `(8,19)`, `(9,25..26)`, `(10,33..34)`, `(11,41)`. Claw-free ranges are now `(5,5..17)`, `(6,9..21)`, `(7,13..25)`, `(8,19..29)`, `(9,25..33)`, `(10,33..37)`, `(11,41)`. Further gains need exact Ramsey values: `R(3,6) = 18` (Kéry) gives `(7,12)`, `R(3,7) = 23` (Graver–Yackel) gives `(8,16..18)`, and `R(3,9) = 36` gives `(10,27..32)`. Plug each into `tihany_claw_free_of_ramsey`.
  - #109 `Erdos628_brooks_theorem_claw_free_5_5.lean` — **Brooks' theorem (ALL `n`, ALL `k ≥ 3`)**, proved by a Kempe-chain argument on vertex-critical graphs with no connectivity theory. It gives claw-free `χ ≤ 8` for `ω ≤ 4`, and claw-free Tihany on `(s−1)(s−2) ≤ 2t+2 ≤ 8s−4`: the new cases `(5,5)`, `(6,9)`, `(7,14)`, `(8,20)`, `(9,27)`, `(10,35)`. Brooks is reusable: any critical counterexample with `χ = s+t−1 > ω` has a vertex of degree `≥ s+t−1`. Next claw-free gaps: `(3,10)` (LT Thm 1.12) and sharper `R(3, m)` bounds (parity bounds done in #110; exact `R(3,6) = 18` would add `(7,12)`).
  - #108 `Erdos628_relaxed_tihany_claw_free_all_s_t.lean` — **relaxed Tihany for ALL claw-free graphs, ALL `(s, t)`**, via the local lemma: in a counterexample `N(w)` is `(min(s,t) − 3)`-degenerate. General graphs: done in #111 (Stiebitz's optimal-pair argument).
  - #107 `Erdos628_relaxed_tihany_s3_all_t.lean` — **relaxed Tihany for `s = 3`, ALL `t`**. Relaxed Tihany is now done for `s ∈ {2, 3}` (and `t ∈ {2, 3}` by symmetry) and whenever `col > χ`. ALL `(s, t)`: done in #111.
  - #106 `Erdos628_stiebitz_decomposition_all_s_t.lean` — **Stiebitz decomposition theorem for ALL `(s, t)`** (`δ ≥ s + t + 1` ⇒ split with `δ ≥ s`, `δ ≥ t`), plus relaxed Tihany whenever `col(G) ≥ s + t`. The low-vertex case is done in #111.
  - #105 `Erdos628_relaxed_dc_all_k_stiebitz_s2.lean` — **relaxed Double-Critical Conjecture for ALL `k`** (Stiebitz 2017 relaxed Tihany, `s = 2`). General `(s, t)`: done in #111. Relaxed Tihany ⟺ "a non-complete `(s+t−1)`-critical graph has disjoint subgraphs of min degree `≥ s−1`, `≥ t−1`" (`stiebitz_form_of_nice_pair` + criticality). With no low vertex this is Stiebitz 1996 (potential `e(A)+e(B)+t|A|+s|B|` over degenerate partitions; proof in Schweser–Stiebitz arXiv 1703.08502). The low-vertex step is done in #111 (Stiebitz's optimal pairs).
  - #104 `Erdos628_tihany_claw_free_region_s_le_10.lean` — **claw-free Tihany on the region `(s−1)(s−2)/2 ≤ t ≤ 4s−3`, ALL `5 ≤ s ≤ 10`** (no clique hypothesis). Brooks done in #109 (one more `t` per `s`, incl. `(5,5)`); parity `R(3, m)` bounds done in #110; next: exact `R(3,6) = 18`, `R(3,7) = 23`.
  - #103 `Erdos628_tihany_line_graph_multigraph_all_ab.lean` — **Tihany for ALL `(s, t)` on line graphs of multigraphs** (Kostochka–Stiebitz 2008) and **DC for ALL `k` on them**. Reusable: `pc`/`kempe` (Kempe swaps for edge colourings via involution orbits), `orb_two`/`orb_three`.
  - #102 `Erdos628_tihany_claw_free_K_s_t_le_4s_minus_3.lean` — **claw-free Tihany with `K_s ⊆ G` for ALL `t ≤ 4s − 3`** (LT 2024 Thm 1.11), plus unconditional claw-free `(2,≤5)`, `(3,≤9)`, `(4,4..13)`, `(5,6..17)`. Next claw-free gaps: `(5,5)` (done in #109 via Brooks), `(3,10)` (LT Thm 1.12: a long Kempe case analysis), `(6, 10..21)` (needs `R(3,5) = 14`).
  - #101 `Erdos628_tihany_close_ab_and_omega_ge_max.lean` — **Tihany for ALL `(s, t)` when `ω ≥ max(s, t)` or `ω = min(s, t)`; ALL `|s − t| ≤ 2` with `K_min(s,t)`**, so `(4, 4)` holds whenever `ω ≥ 4`. Remaining gaps per `(s, t)`: `ω < min(s, t)` and `min < ω < max` with `max − min ≥ 3` (for example `(3, 6)` at `ω ∈ {4, 5}`). The general chain argument needs windows of size `t − 1` but the witness lemma only controls `s`-cliques.
  - #100 `Erdos628_tihany_all_ab_and_dc_alpha_le_two.lean` — **Tihany for ALL `(s, t)` and Double-Critical for ALL `k` on graphs with `α ≤ 2`** (BKPS 2009), unconditional and self-contained (own Gallai lemma via alternating-orbit parity). Reusable for claw-free graphs, since every neighbourhood of a claw-free graph has `α ≤ 2`. Note: OMA already has proofs of the `independence_number_2` and `quasi_line` variants by other solvers, so do not submit duplicates.
  - #99 `Erdos628_tihany_all_ab_C4_free_hereditary_bisimplicial.lean` — **Tihany for ALL `(s, t)` on `C_4`-free graphs with hereditary bisimplicial vertices** (Song, arXiv 2607.20376), hence all even-hole-free graphs modulo Chudnovsky–Seymour (hypothesis `hbis`). Supersedes the even-hole-free `ω`-range files #90/#92.
  - #98 `Erdos628_tihany_3_5_complete.lean` — **capstone: Erdős–Lovász Tihany `(3, 5)` is COMPLETE for all graphs** (`erdos_lovasz_tihany_3_5`, Stiebitz 1988). It is self-contained: the `(3,3)/(3,4)` file covers `ω ≤ 3, 5, 6`, and #97 covers `ω = 4`.
  - #97 `Erdos628_tihany_3_5_omega4_complete.lean` — `tihany_3_5_omega4`, following Stiebitz's proof (Song's survey §3). Take maximal `Good` sequences (prefixes uniquely `4`-colourable, each vertex closing a triangle) and the last vertex's triangle `K` with lexicographically maximal indices. Vertices of `X` complete to `K` are then monochromatic, which gives three outside vertices `uᵢ` complete to `K` with `G - X - uᵢ` bipartite. The odd-walk `descent` then reroutes a shortest odd closed walk through `x_r`. Note: use `omega` only before many `Fin` disequalities enter the context, because its case-splitting blows up.
  - #96 `Erdos628_dc_k8_claw_free_complete.lean` — **capstone: `k = 8` claw-free double-critical is COMPLETE** (`dc_k8_claw_free_impossible`, Rolek–Song 2017 Thm 1.6), self-contained concatenation of the no-apex file + #95.
  - #95 `Erdos628_dc_k8_claw_free_not_10_regular.lean` — no `10`-regular non-apex claw-free `8`-chromatic DC graph. Key lemma `partner_colour_not_good`: for `u ∈ N(x) \ N[y]`, `v ∈ N(x) ∩ N(y)` of the same colour, `v` meets every other colour class of `N(x) - y`. Then `struct_deg3` (`B` complete to `C`), `exists_non3` (`H` not `2`-regular), and `no_non3` (a `4`-vertex non-edge path at a second vertex `u'`).
  - #94 `Erdos628_dc_all_k_deg_kp1_nbrs_deg_ge_kp3.lean` — all `k ≥ 4`: non-apex `deg(x) = k + 1` ⇒ every neighbour `y` has `deg(y) ≥ k + 3` (no claw-free, no local-apex restriction); corollaries `dc_no_adj_deg_kp1_kp2` and **`dc_k8_claw_free_is_10_regular`** (no apex + `deg ∈ {9, 10}` ⇒ `10`-regular).
  - #93 `Erdos628_dc_K4_free_C5_clone_7n_ge_24k.lean` — self-contained (no `hAES`): `N(u)` bipartite / contains `C_5` (clone `3`-colouring) / odd girth `≥ 7`, giving `12δ ≤ 7n ∨ 9δ + 3k ≤ 6n + 16 ∨ δ + 3k ≤ n + 12` for ANY `K_4`-free `G` with `χ ≥ k`; **`24k ≤ 7n + 14`** for all `k ≥ 8` with `δ ≥ 2k`.
  - #91 `Erdos628_dc_K4_free_all_k_5n_ge_16k.lean` — self-contained `R(3, 3) ≤ 6`, `R(3, 4) ≤ 9`, `K_4`-free `χ ≤ (m + 7) / 3`, `8δ ≤ 5n ∨ δ + 3k - 12 ≤ n`, **`16k ≤ 5n`** for all `k ≥ 8, δ ≥ 2k`, and `k = 7, δ ≥ 14 ⇒ n ≥ 23`.
  - #92 `Erdos628_tihany_even_hole_free_general_ab_omega_bounds.lean` — closes all `2ω < a + b` for even-hole-free `(a, b)` Tihany, plus exact `(a, a)` structure at `ω = a + 1`.
  - #90 `Erdos628_tihany_even_hole_free_omega_ap1_and_3_5_complete.lean` (even-hole-free Tihany `ω = a + 1` & complete `(3, 5)`).
- **WIP on `compute/tier2` only:** none yet (see §4 for the next targets).
- **Counterexample Hunters:** `scripts/erdos628_counterexample_hunter.cpp`, `v2`, and `erdos628_critical_hunter.cpp` tested 49,362 non-circulant Cayley graphs (`Z_a × Z_b`, `D_m`) + Paley/Schläfli/Kneser/strong-product + 403 genuine `6,7,8`-edge-critical `K_r`-free graphs (`k = 6` DC, `(4, 4)`, `(3, 6)`): 0 counterexamples.
- **Scope Rules:** Do NOT touch Claude Code's problems (`#901`, `#195`, `#64`, `#810`, `#848`, `#468`, `#1146`). Do NOT submit duplicate OMA PRs (`k = 4` and `k = 5` double-critical are already merged upstream).

## 4. Open High-Value Research Angles (Grand-Proof Roadmap)
1. **DONE — `(3, 5)` Tihany for ALL graphs (Files #97, #98); ALL `(s, t)` for even-hole-free graphs (File #99, modulo Chudnovsky–Seymour) and for `α ≤ 2` graphs (File #100); ALL `(s, t)` with `ω ∉ (min, max)` except `ω < min`, and ALL `|s − t| ≤ 2` with `ω ≥ min` (File #101), so `(4, 4)` reduces to `K_4`-free graphs; claw-free with `K_s` and `t ≤ 4s − 3` (File #102); line graphs of multigraphs for ALL `(s, t)` (File #103).** All six known Tihany cases are now in Lean 4. Next open Tihany cases: `(2, 5)` (= double-critical `k = 6`), `(3, 6)`, `(4, 4)`. Earlier `ω = 4` notes:
   - Already closed: `ω ∈ {2, 3, 5, 6}` for all `(3, b)`.
   - At `ω = 4`: we have `|F(Q)| ≥ 16`, `χ(G - F(Q)) ∈ {3, 4}`, **`n ≥ 21`**, `deg(v) ≥ 12` on triangles, unique `4`-coloring of `F(Q)`, `b`-critical & `(b + 1)`-critical complement tightness (triangle-free edges in `G - H`, double-critical edges in `H`), odd-cycle color saturation & Kempe chains, flower + odd-cycle dichotomy, `G - F(Q) ∉ {K_3, C_5, K_4, diamond, paw, K_3 ⊔ {w}}`, and **100% closed for even-hole-free graphs** (File #90, GHA `52696952520` ✅).
   - Closing `ω = 4` completes **all 6 known cases** of Erdős–Lovász Tihany (`(2,2), (2,3), (2,4), (3,3), (3,4), (3,5)`) in Lean 4.
2. **DONE — `k = 8` Claw-Free Double-Critical (Rolek–Song 2017), File #96.** Possible extension: `t = 9` claw-free looks OPEN in the literature (Rolek–Song stop at `t ≤ 8`). Non-apex degrees there are `{10, 11, 12}`. The plain `partner_colour_not_good` count fails at `d = D = 12, deg_H = 4`, so new ideas are needed. Notes on the `k = 8` case:
   - `k = 5, 6, 7` are 100% closed (`main`). At `k = 8`, we proved unconditionally NO apex vertex, `deg(u) ∈ {9, 10}`, `ω(G) ∈ {5, 6}` (via `R(3, 4) = 9`), `n ≥ 17` (`3δ + 6 ≤ 2n`), `deg = 9 ⇒ K_9 - C_9` or `K_1 + (K_8 - C_8)`, no two adjacent degree-`(k+1)` non-apex vertices (all `k ≥ 4`), `deg = 10` equitable `5`-coloring & no local apex (`non_deg ∈ {2, 3}`), `N(w) ∩ B(u)` is a clique, and true-twin `K_1 + (K_8 - C_8)` neighbors have `deg(w) = 10`.
   - DONE (#94): every neighbour of a degree-`(k+1)` non-apex vertex has degree `≥ k + 3` (all `k`), so `k = 8` claw-free ⇒ `10`-regular. Next: rule out `10`-regular (Rolek–Song Claims 2–6: `2 ≤ δ(H) ≤ Δ(H) ≤ 3` for `H = complement of G[N(x)]`, `H` not `2`-regular, then the `A, B, C, D` colour-class argument with an extremal choice of `y`).
3. **General-`k` Double-Critical (`k ≥ 6`, `R1.H1.R1.H3`):**
   - `K_4`-free branch (`ω = 3`): we proved Andrásfai–Erdős–Sós (1974), `α(G) ≥ k - 2` (all `k ≥ 4`), AES equality stability (`C_5[r]` has false twins), **`δ(G) ≥ 11` & `n ≥ 20` at `k = 6`** (`n ≥ 21` at `deg = 11`), **`δ(G) ≥ 13` & `n ≥ 21` at `k = 7`**, **`δ(G) ≥ 2k` & `n ≥ 3k + 2` for ALL `k ≥ 8`** (`n ≥ 26` at `k = 8`), via general **`n ≥ ⌊3δ/2⌋ + 2`** for all `δ ≥ 12`. File #91 (GHA `52699477576` ✅) lifts this to **`5n ≥ 16k` (`n ≥ ⌈16k/5⌉`) for ALL `k ≥ 8`** (no `δ` cap) and `n ≥ 23` for `k = 7, δ ≥ 14`.
   - DONE (#93): `24k ≤ 7n + 14` (`≈ 3.43k`) without Häggkvist. Next `K_4`-free steps: a `C_7`-clone case (odd girth exactly `7`) lifts the bottleneck `12δ ≤ 7n` to `13δ + 3k ≤ 8n + 16`, making the `C_5` branch (`≈ 3.5k`) binding; then `R(4, 4) ≤ 18` (`χ ≤ (m + c)/4`) improves the `C_5` branch.
   - `ω = k - 2` branch (`R1.H1.R1.H3.R1.H1`): we proved `δ(G - Q) ≥ 4` (`≥ 5` at `k = 6`), `|N(q₁) ∩ N(q₂) ∩ Qᶜ| ≥ 2`, `2(k - 2)(k - 3) ≤ ∑_{z ∉ Q} d_Q(z)(d_Q(z) - 1) ≤ (k - 4) e(Q, Qᶜ)`, unique `(k - 3)`-coloring of `Q`-petals inside `N(q₀)`, and no neighbor of `q₀` hits all `k - 3` petals.
   - `k = 6, δ = 8` branch: `non_deg ∈ {2, 3}`, no local apex, unique `(3, 3, 2)` color profile, `|N(w) ∩ B(u)| ≥ non_deg_{N(u)}(w) ≥ 2`. Next: formalize `no_adj_8_8` purely algebraically in Lean 4.
4. **DONE — Relaxed Erdős–Lovász Tihany for ALL `(s, t)` on ALL graphs (Stiebitz 2017), File #111.** The relaxed `χ/col` form is fully settled. The `χ/χ` conjecture itself is still open beyond the six known cases and the special classes above.
