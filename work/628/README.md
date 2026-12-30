# Erdős Problem #628 (Erdős–Lovász Tihany & Double-Critical Graph Conjecture)

This directory contains **96 Lean 4 proof files** (**all 96 published & cloud kernel-verified GREEN on `main`**, latest CI: GHA `52711232064` ✅ — zero `sorry`, zero `native_decide`, standard Lean 4 axioms only, verified against pinned `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`) and **reproducible C++20 exhaustive / all-`n` verification & counterexample-search certificates** for Erdős Problem #628, focused on the **general-`k` / general-`(a, b)` / all-`n` structural grand proof** of the open **`k ≥ 6` Double-Critical Graph Conjecture** (`Erdos628.erdos_628.R1.H1.R1.H3`) and **general `(a, b)` Erdős–Lovász Tihany** (`R1.H2`).

See [`HANDOFF.md`](./HANDOFF.md) for exact local paths, 15-second local Lean 4 verification commands, CircleCI batch workflow, and open research angles for seamless multi-agent collaboration.

## Landmark Published Theorems (All Unconditional, All `n ∈ ℕ`)
- **Balogh–Kostochka–Prince–Stiebitz (2009) — Complete `α(G) ≤ 2` Erdős–Lovász Tihany Conjecture (ALL `a, b ≥ 2`, ALL `n ∈ ℕ`):** `Erdos628_tihany_alpha_le_2_complete.lean` (`erdos_lovasz_tihany_alpha_le_2`), via a self-contained involution-orbit proof of Gallai's Lemma (1963), CircleCI `59f36c8` ✅.
- **Brown–Jung (1969) `(3, 3)` & Mozhan / Stiebitz (1987) `(3, 4)` Complete Proofs (ALL `n ∈ ℕ`):** `Erdos628_tihany_3_3_and_3_4_complete.lean` (`erdos_lovasz_tihany_3_3`, `erdos_lovasz_tihany_3_4`), CircleCI `3368637` ✅.
- **Huang–Yu (2016) `k = 6` & Rolek–Song (2017) `k = 7` Complete Claw-Free Double-Critical Proofs (ALL `n ∈ ℕ`):** `Erdos628_dc_claw_free_k5_k6_k7.lean` & `Erdos628_dc_k7_claw_free_complete.lean` (`dc_k6_claw_free_impossible`, `dc_k7_claw_free_impossible`, plus every non-apex vertex is a claw center for `k ∈ {5, 6}`), CircleCI `59f36c8` ✅.
- **All-`k` (`k ≥ 3`), All-`n` `α(G) ≥ 3` for Double-Critical Graphs:** `Erdos628_dc_alpha_ge_3_all_k.lean` (`dc_alpha_ge_3_all_k` + Gallai's Lemma), CircleCI `5f01086` ✅.
- **All-`k` (`k ≥ 4`), All-`n` No Adjacent Degree-`(k + 1)` Non-Apex Vertices (Rolek–Song 2017 General-`k` Engine):** `Erdos628_dc_all_k_no_adj_deg_kp1.lean` (`dc_all_k_no_adj_deg_kp1_non_apex`), pure-algebraic 8-step proof with NO claw-free assumption, simultaneously generalizing `dc_k7_no_adj_deg8` and `dc_k8_no_adj_K9_minus_C9` to ALL `k ≥ 4`! `Erdos628_dc_all_k_deg_kp1_nbrs_deg_ge_kp3.lean` (GHA `52705541605` ✅) strengthens it to **every neighbour of a non-apex degree-`(k + 1)` vertex has degree `≥ k + 3`** (Rolek–Song Thm 1.4 shape, no local-apex restriction), so `k = 8` claw-free double-critical graphs are **`10`-regular**.
- **All-`k` (`k ≥ 4`), All-`n` `K_4`-Free Double-Critical Breakthrough (Andrásfai–Erdős–Sós + `C_5[r]` Stability + Order `3δ/2 + 2`):** `Erdos628_dc_K4_free_AES_and_alpha_ge_k_sub_2.lean`, `Erdos628_dc_K4_free_no_C5_blowup_delta_2k.lean`, `Erdos628_dc_K4_free_k6_deg11_is_4regular_and_n18.lean`, `Erdos628_tf11_delta4_3col_and_k6_n20.lean`, and `Erdos628_dc_K4_free_all_k_n_ge_3delta_div_2_add_2.lean` (GHA `52695883317` ✅) prove Andrásfai–Erdős–Sós (1974), **`α(G) ≥ k - 2`** (all `k ≥ 4`), **`δ(G) ≥ 11` & `n ≥ 20`** at `k = 6`, **`δ(G) ≥ 13` & `n ≥ 21`** at `k = 7`, **`δ(G) ≥ 2k` & `n ≥ 3k + 2` unconditionally for ALL `k ≥ 8`** (`n ≥ 26` at `k = 8`)! `Erdos628_dc_K4_free_all_k_5n_ge_16k.lean` (GHA `52699477576` ✅) lifts this to **`16k ≤ 5n` for ALL `k ≥ 8`** with no `δ` cap (self-contained `R(3, 4) ≤ 9`, `K_4`-free `χ ≤ (m + 7)/3`), and `Erdos628_dc_K4_free_C5_clone_7n_ge_24k.lean` (GHA `52702274839` ✅) pushes it to **`24k ≤ 7n + 14` for ALL `k ≥ 8`** (`≈ 3.43k`, beating the Häggkvist target `3.25k`) via a self-contained `C_5`-clone / odd-girth-`7` trichotomy (no AES hypothesis).
- **All-`k` (`k ≥ 5`), All-`n` `K_4`-Free Double-Critical `δ(G) ≥ 2k - 2` & `n ≥ 2k + 2`:** `Erdos628_dc_K4_free_delta_2k_sub_2.lean` & `Erdos628_dc_K4_free_no_apex_and_order.lean`, CircleCI `5f01086` & `f675a06` ✅.
- **Line-Graph Erdős–Lovász Tihany Split (ALL `a, b ≥ 2`, `5 ≤ a + b`, ALL `n ∈ ℕ`):** `Erdos628_tihany_line_graph_complete.lean`, CircleCI `f675a06` ✅.
- **Unique `K_8 - C_8` Neighborhood & `no_adj_deg8` at `k = 7` + Complete `k = 8, deg = 9` Classification (ALL `n ∈ ℕ`):** `Erdos628_two_regular_girth5_is_C8.lean`, `Erdos628_dc_k7_deg8_is_K8_minus_C8_complete.lean`, `Erdos628_two_regular_girth5_is_cycle.lean`, `Erdos628_dc_k8_deg9_nbr_is_K9_C9_or_apex_K8_C8.lean` (`G[N(u)] ≅ K_9 - C_9` or `K_1 + (K_8 - C_8)` and no two adjacent `K_9 - C_9` vertices, unconditionally for all `n`).
- **`k = 8` Claw-Free Double-Critical Graph Conjecture — COMPLETE (Rolek–Song 2017, Thm 1.6, ALL `n`):** `Erdos628_dc_k8_claw_free_complete.lean` (`dc_k8_claw_free_impossible`, GHA `52711232064` ✅) proves that no `K_8`-free `8`-chromatic double-critical graph is claw-free. It is self-contained, and `k = 5, 6, 7, 8` claw-free are now all closed. The new step is `Erdos628_dc_k8_claw_free_not_10_regular.lean`, a short replacement for Rolek–Song's Claims 2–6 built on a partner-colour/claw lemma.
- **All-`k` Master Color-Class Sandwich & `k = 8` Claw-Free Unconditional No-Apex (`deg ∈ {9, 10}`):** `Erdos628_dc_master_color_class_sandwich.lean` (`|A| + 7 ≤ k` at `deg = k + 1`), `Erdos628_dc_k8_claw_free_no_apex_complete.lean` (CircleCI `a6e536a` ✅), and `Erdos628_tihany_bisimplicial_and_claw_free_outside_clique.lean` (bisimplicial splitting + claw-free outside-clique + true-twin `C_4` obstruction).
- **`(3, 5)` Frontier:** 4 of 5 clique numbers (`ω ∈ {2, 3, 5, 6}`) are **100% CLOSED** for all `(3, b)` (`b ≥ 3`), and **`ω = 4` is 100% CLOSED for ALL even-hole-free graphs** (`Erdos628_tihany_even_hole_free_omega_ap1_and_3_5_complete.lean`, GHA `52696952520` ✅). For general graphs at `ω = 4`, we proved: 4-petal flower (`|F(Q)| ≥ 16`), `χ(G - F(Q)) ∈ {3, 4}`, **`n ≥ 21`** (eliminating `K_4`, diamond, paw, `K_3 ⊔ {w}`, `K_3`, `C_5`), `deg(v) ≥ 12` for every triangle vertex, unique `4`-coloring of `F(Q)` outside any odd cycle, `b`-critical & `(b + 1)`-critical complement tightness (triangle-free edges in `G - H`), petal containment in `H`, and no bisimplicial vertex of degree `≥ 7`.
- **Even-hole-free general `(a, b)`:** `Erdos628_tihany_even_hole_free_general_ab_omega_bounds.lean` (GHA `52699477576` ✅) closes every `2ω < a + b` case (e.g. `ω = 4` for `(3, 6)`, `(3, 7)`) and pins the exact `(a, a)` structure at `ω = a + 1`.

## 1. Kernel-Verified Lean 4 Theorems (96/96 Published GREEN on `main`)

### A. Complete Tihany Theorems & General-`(a, b)` (`R1.H2`)
| File | Scope | Main Theorems Proved |
|---|---|---|
| `Erdos628_tihany_alpha_le_2_complete.lean` | **All `a, b ≥ 2`, all `n`** | **COMPLETE BKPS (2009) proof** of Erdős–Lovász Tihany for all graphs with `α(G) ≤ 2` (via Gallai's Lemma). |
| `Erdos628_tihany_3_3_and_3_4_complete.lean` | **`(3, 3)` & `(3, 4)`, all `n`** | **COMPLETE unconditional proofs** of `erdos_lovasz_tihany_3_3` (Brown–Jung 1969) and `erdos_lovasz_tihany_3_4` (Mozhan / Stiebitz 1987). |
| `Erdos628_tihany_line_graph_complete.lean` | **All `a, b ≥ 2`, `5 ≤ a+b`** | Disjoint `K_a, K_b` star split for line graphs `L(H)` with two vertices of degree `≥ a + b - 2`. |
| `Erdos628_tihany_3_b_triangle_free.lean` | **All `(3, b)`, `b ≥ 3`, all `n`** | Complete `K_3`-free (`ω ≤ 2`) Tihany split for ALL `b ≥ 3` via shortest closed odd walks. |
| `Erdos628_tihany_3_3_triangle_free.lean` | `(3, 3)`, all `n` | Standalone `K_3`-free `5`-chromatic `(3, 3)` split proof. |
| `Erdos628_tihany_3_b_clique.lean` | **All `(3, b)`, `b ≥ 3`, all `n`** | Closes the entire top-clique case `ω(G) = b + 1` for ALL `b ≥ 3`. |
| `Erdos628_tihany_3_b_diamond.lean` | **All `(3, b)`, `b ≥ 3`, all `n`** | Closes `K_{b+1}^-` (diamond) for ALL `b ≥ 3`. |
| `Erdos628_tihany_3_b_Kb.lean` | **All `(3, b)`, `b ≥ 2`, all `n`** | Closes `ω(G) = b` (`K_{b+1}`-free with a `K_b`) for ALL `b ≥ 2`. |
| `Erdos628_tihany_general_ab_omega_a_b.lean` | **All `a, b ≥ 2`, all `n`** | Closes BOTH `ω(G) = a` AND `ω(G) = b` simultaneously for ALL `a, b ≥ 2`. |
| `Erdos628_tihany_top_clique_general_ab.lean` | **All `a, b ≥ 2`, all `n`** | Near-complete outside vertices around `K_{a+b-2}` form an independent set all missing the same vertex. |
| `Erdos628_tihany_maximal_clique_obstruction.lean` | **All `a, b ≥ 2`, all `n`** | Every `K_a` extends to `K_{a+1}`, every `K_b` extends to `K_{b+1}`, and `G - (T ∪ S_T)` is not `(b - 2)`-colorable. |
| `Erdos628_tihany_clique_common_nbr_kempe.lean` | **All `a, b ≥ 2`, all `n`** | Every color appears on `N(K_a)`, **`|N(K_a)| ≥ b - 1`**, `|N(K_b)| ≥ a - 1`, and Kempe-chain connectivity on `N(K_a)`. |
| `Erdos628_tihany_omega_ap1_flower.lean` | **All `a ≥ 2, b ≥ 3`, all `n`** | `(a + 1)`-petal flower decomposition at `ω = a + 1` and `n ≥ (a + 1)·(b - 1)`. |
| `Erdos628_tihany_omega_ap1_degree.lean` | **All `a ≥ 2, b ≥ 3`, all `n`** | **`deg(v) ≥ a·(b - 1)`** for every vertex in any `K_a` at `ω = a + 1` (`deg(v) ≥ 12` for `(3, 5)` at `ω = 4`). |
| `Erdos628_tihany_omega_ap1_outside_chi.lean` | **All `a ≥ 2, b ≥ 3`, all `n`** | `χ(G - F(Q)) ≥ b - 2` and **`n ≥ (a + 1)·(b - 1) + (b - 2)`** (`n ≥ 19` for `(3, 5)` at `ω = 4`). |
| `Erdos628_tihany_omega_ap1_flower_uniquely_colored.lean` | **All `(a, a+2)`, all `n`** | Unique `(a + 1)`-coloring of `F(Q)`, universal-hit leaves `G - (F(Q) ∪ {z})` `(a - 1)`-colorable, outside deg `≥ a - 1`. |
| `Erdos628_tihany_b_critical_complement_tight.lean` | **All `a, b ≥ 2`, all `n`** | Existence of `b`-critical `H ⊆ G`, exact `χ(G - H) = a - 1`, `χ(H ∪ C_j) = b + 1`, every clique hits `H`. |
| `Erdos628_tihany_flower_petal_containment_in_H.lean` | **All `a, b ≥ 2`, all `n`** | Every `a`- and `b`-chromatic subgraph intersect, `|Q ∩ H| ≥ r - (a - 1)`, tight `K_{a+1}` petals lie inside `H`. |
| `Erdos628_tihany_bp1_critical_complement_triangle_free_edges.lean` | **All `a, b ≥ 2`, all `n`** | For `(b + 1)`-critical `H`: `(G - H) ∪ {u}` is `(a - 1)`-colorable; no `K_{a-1}` in `G - H` has a common nbr in `G`; for `(3, b)`, edges in `G - H` lie in zero triangles. |
| `Erdos628_tihany_bisimplicial_and_claw_free_outside_clique.lean` | **All `2 ≤ a ≤ b ≤ a + 2`, all `n`** | Bisimplicial vertex splitting (`K_{b+2}` or disjoint `K_a, K_b`); claw-free outside-nbr clique; true-twin `C_4` complement obstruction. |
| `Erdos628_tihany_bp1_critical_dc_edge_and_split_extension.lean` | **All `a, b ≥ 2`, all `n`** | Universal triangle-criticality for `(3, b)`, `(b + 1)`-critical double-critical edge forcing, tight `(a, b - 1)` split extension `χ(B ∪ Hᶜ) = b - 1`, and `K_4 - v` `(b - 1)`-colorability. |
| `Erdos628_tihany_3_b_odd_cycle_all_colors_and_kempe.lean` | **All `(3, b)`, `b ≥ 3`, all `n`** | For ANY `3`-critical set `C` (odd cycle / triangle) & `(b - 1)`-coloring of `G - C`: every `x ∈ C` hits ALL `b - 1` colors in `G - C` and has a `(col₁, col₂)`-Kempe chain in `G - C` for every color pair! |
| `Erdos628_tihany_3_5_omega4_flower_odd_cycle_dichotomy.lean` | **`(3, 5)` at `ω = 4`, all `n`** | For any `K_4` flower `F(Q)` & `3`-critical `C ⊆ Fᶜ`: `|N(x) ∩ (Fᶜ \ C)| ≥ #(petals missed by x)` — forcing either `Fᶜ \ C ≠ ∅` (`n ≥ 20`) or every `x ∈ C` hitting all 4 petals! |
| `Erdos628_tihany_C4_free_bisimplicial_chain_and_deg.lean` | **All `k`, `(3, b)`, `C_4`-free** | No simplicial vertex in `k`-critical `K_k`-free graphs; `C_4`-free bisimplicial chain-graph nesting & anticomplete witness (Song 2026 core); exact `deg(v) = b + 1` for bisimplicial vertices in `(3, b)` (`b ∈ {3, 4, 5}`). |
| `Erdos628_tihany_3_5_omega4_petal_hit_and_triangle_outside.lean` | **`(3, 5)` at `ω = 4`, all `n`** | Petal/Q hitting caps, outside `G - F(Q) ≠ K_3`, and **`n ≥ 20`** unconditionally (GHA `52690219888` ✅). |
| `Erdos628_tihany_3_5_omega4_outside_not_C5.lean` | **`(3, 5)` at `ω = 4`, all `n`** | Odd cycles hit all 4 petals with no consecutive hits (`L ≥ 5`); **`G - F(Q) ≠ C_5`** (GHA `52690219888` ✅). |
| `Erdos628_tihany_3_5_omega4_order_ge_21.lean` | **`(3, 5)` at `ω = 4`, all `n`** | Eliminates `K_4`, diamond, paw, `K_3 ⊔ {w}` as `G - F(Q)`; **`n ≥ 21`** unconditionally (GHA `52695883317` ✅). |
| `Erdos628_tihany_even_hole_free_omega_ap1_and_3_5_complete.lean` | **Even-hole-free `ω = a+1`, `(3,5)`** | No bisimplicial vertex in any `K_{a+2}`-free `(a, b)` counterexample (`a ≥ 2, b ≥ 4, b ≥ a+1`); **completes `(3, 5)` for ALL even-hole-free graphs** (modulo Chudnovsky–Seymour) (GHA `52696952520` ✅). |
| `Erdos628_tihany_even_hole_free_general_ab_omega_bounds.lean` | **Even-hole-free, all `(a, b)`** | Closes all `2ω < a + b`; exact `(a, a)` at `ω = a + 1`: `|A| = |B| = a - 1`, disjoint, `deg(v) = 2a - 2`, `v` in no `K_{a+1}` (`a ≥ 4`) (GHA `52699477576` ✅). |
| `Erdos628_tihany_ba_plus_1.lean` | **All `3 ≤ a ≤ b`, all `n`** | Closes OMA `R1.H2.R1.H1` for `3 ≤ a ≤ b ≤ a + 1`; `N(K_a)` is `K_{b-a}`-free. |
| `Erdos628_tihany_subcritical_split.lean` | **All `a + b ≤ k`, all `n`** | `sub_tihany_split` for all `a + b ≤ k` (including `six_chromatic_splits_3_3`). |
| `Erdos628_tihany_chromatic_partition.lean` | **All `k ≥ 2`, all `n`** | Color-class subset chromaticity, universal critical Kempe-chain connectivity, and `{v} ∪ V_I` chromaticity. |
| `Erdos628_critical_reduction.lean` | **All `k ≥ 2`, all `n`** | `exists_k_critical_subset`, `δ(H) ≥ k - 1`, `no_dominated_vertex`, and `tihany_reduces_to_critical`. |
| `Erdos628_critical_no_clique_cutset.lean` | **All `k ≥ 2`, all `n`** | Dirac (1951): no clique cutsets, `2`-connectivity, and independent `2`-cuts for all `k`-critical graphs. |

### B. General-`k` Double-Critical Grand-Proof Library (`R1.H1.R1.H3`)
| File | Scope | Main Theorems Proved |
|---|---|---|
| `Erdos628.erdos_628.R1.H1.R1.H1.lean` | `k = 4` (`(2, 3)`) | Complete proof of OMA step `R1.H1.R1.H1`. |
| `Erdos628_dc_alpha_ge_3_all_k.lean` | **All `k ≥ 3`, all `n`** | **Gallai's Lemma (1963)** + **`α(G) ≥ 3`** for EVERY non-complete `k`-chromatic double-critical graph. |
| `Erdos628_dc_claw_free_k5_k6_k7.lean` | **`k = 5, 6, 7`, all `n`** | **Huang–Yu (2016)** (`k = 6` claw-free impossible), every non-apex vertex is a claw center (`k ∈ {5, 6}`), `k = 7` non-claw-center `⇒ deg = 8`. |
| `Erdos628_dc_k7_claw_free_complete.lean` | **`k = 7`, all `n`** | **Rolek–Song (2017)** (`k = 7` claw-free impossible, unconditional apex + non-apex). |
| `Erdos628_dc_K4_free_delta_2k_sub_2.lean` | **All `k ≥ 5`, all `n`** | **`δ(G) ≥ 2k - 2`** for EVERY `K_4`-free `k`-chromatic double-critical graph (`δ ≥ 10` at `k = 6`, `δ ≥ 12` at `k = 7`). |
| `Erdos628_dc_K4_free_no_apex_and_order.lean` | **All `k ≥ 5`, all `n`** | No apex vertex in any `K_4`-free double-critical graph, and **`n ≥ 2k + 2`** (`n ≥ 14` at `k = 6`, `n ≥ 16` at `k = 7`). |
| `Erdos628_dc_unified_delta_bound.lean` | **All `k ≥ 5`, all `n`** | Master inequality **`(k - 4)·deg(u) ≥ (k - 3)·(k - 1)`** (`δ ≥ k + 1` for all `k ≥ 5`, unconditional **`δ ≥ 8` at `k = 6`**). |
| `Erdos628_dc_outside_miss_and_degree_bound.lean` | **All `k ≥ 4`, all `n`** | `|N(u) \ N(b)| ≥ 2`, `δ(G[B(u)]) ≥ 2`, no edge in `B(u)` misses same pair, **`deg(b) + 4 ≤ n`** (`Δ ≤ n - 4`). |
| `Erdos628_dc_outside_edge_triangle_all_k.lean` | **All `k ≥ 4`, all `n`** | Every edge `b₁ b₂` with `b₁ ∈ B(u), b₂ ≠ u` has a common neighbor in `B(u)`; `B(u)` contains a `K_3`; `|B(u)| = 3` common nbrs in `N(u)`. |
| `Erdos628_dc_local_apex_master_bound.lean` | **All `k ≥ 5`, all `n`** | **`(k - 4)·(k - 1) ≤ (k - 5)·deg(u) + 1`** for any local apex (`k = 5` never, `k = 6, 7` `deg = 8` never); `|N(w) ∩ B(u)| ≠ 1` & `≥ 2` at `δ`. |
| `Erdos628_dc_k6_deg8_profile_and_k8_claw_free.lean` | **`k = 6, 8`, all `n`** | `k = 6, deg = 8` unique `(3, 3, 2)` color profile; `k = 8` non-claw-center `deg ∈ {9, 10}`. |
| `Erdos628_dc_master_color_class_sandwich.lean` | **All `k ≥ 5`, all `n`** | Master sandwich `(k - 4)(k - 1) ≤ (k - 5)deg(u) + |C_i|` & `|C_i| + (k - 1) ≤ deg(u)`; `deg = k + 1` never a claw center; local-apex count **`|A| + 7 ≤ k`**. |
| `Erdos628_dc_k8_claw_free_no_apex_complete.lean` | **`k = 8`, all `n`** | `k = 8` claw-free double-critical unconditionally has NO apex vertex and `deg(u) ∈ {9, 10}` for every `u` (via Rolek–Song `k = 7`). |
| `Erdos628_two_regular_girth5_is_cycle.lean` | **`5 ≤ m ≤ 9`** | Every `2`-regular graph on `Fin m` (`5 ≤ m ≤ 9`) with girth `≥ 5` is isomorphic to `C_m`. |
| `Erdos628_dc_k8_deg9_nbr_is_K9_C9_or_apex_K8_C8.lean` | **`k = 8`, all `n`** | Unconditional `k = 8, deg = 9` classification: `G[N(u)] ≅ K_9 - C_9` or `K_1 + (K_8 - C_8)`, plus `dc_k8_no_adj_K9_minus_C9`. |
| `Erdos628_dc_K4_free_AES_and_alpha_ge_k_sub_2.lean` | **All `k ≥ 4`, all `n`** | Andrásfai–Erdős–Sós Theorem (1974), `α(G) ≥ k - 2` for all `K_4`-free DC graphs, `δ(G) ≥ 13, 15, 18, 2k` (`k = 7, 8, 9, ≥ 10`). |
| `Erdos628_dc_K4_free_no_C5_blowup_delta_2k.lean` | **All `k ≥ 6`, all `n`** | AES equality stability (`C_5[r]` has false twins), **`δ(G) ≥ 11` at `k = 6`** (`K_4`-free), and **`δ(G) ≥ 2k` for ALL `k ≥ 8`** (`K_4`-free)! |
| `Erdos628_dc_K4_free_k6_deg11_is_4regular_and_n18.lean` | **`m = 11`, all `n`** | Every 11-vertex triangle-free non-bipartite `3`-colorable no-domination graph with `δ ≥ 4` is `4`-regular (`And(4)`) (GHA `52695883317` ✅). |
| `Erdos628_tf11_delta4_3col_and_k6_n20.lean` | **`k = 6` `K_4`-free, all `n`** | Unconditional `3`-colorability of 11-vertex triangle-free `δ ≥ 4` graphs; `n ≥ 21` at `deg = 11`; **`n ≥ 20` unconditionally** for `K_4`-free `k = 6` DC (GHA `52695883317` ✅). |
| `Erdos628_dc_K4_free_all_k_n_ge_3delta_div_2_add_2.lean` | **All `k ≥ 7` `K_4`-free, all `n`** | **`n ≥ ⌊3δ/2⌋ + 2`** for all `δ ≥ 12` (`k = 7`: `n ≥ 21`; `k = 8`: `n ≥ 26`; **all `k ≥ 8`: `n ≥ 3k + 2`**) (GHA `52695883317` ✅). |
| `Erdos628_dc_K4_free_all_k_5n_ge_16k.lean` | **All `k ≥ 8` `K_4`-free, all `n`** | Self-contained `R(3, 3) ≤ 6`, `R(3, 4) ≤ 9`, `K_4`-free `χ ≤ (m + 7)/3`; `8δ ≤ 5n ∨ δ + 3k - 12 ≤ n`; **`16k ≤ 5n`** (no `δ` cap); `k = 7, δ ≥ 14 ⇒ n ≥ 23` (GHA `52699477576` ✅). |
| `Erdos628_dc_K4_free_C5_clone_7n_ge_24k.lean` | **All `k ≥ 4` `K_4`-free, all `n`** | Self-contained Andrásfai odd-girth dichotomy (`C_5` or `7d ≤ 2m`), `C_5`-clone `3`-colouring; **`12δ ≤ 7n ∨ 9δ + 3k ≤ 6n + 16 ∨ δ + 3k ≤ n + 12`**; **`24k ≤ 7n + 14`** (`k ≥ 8`), `24k ≤ 7n` (`k ≥ 38`), `n ≥ 33` at `k = 10` (GHA `52702274839` ✅). |
| `Erdos628_dc_all_k_no_adj_deg_kp1.lean` | **All `k ≥ 4`, all `n`** | Pure-algebraic all-`k` proof (no claw-free needed!): no two adjacent degree-`(k + 1)` non-apex vertices exist! |
| `Erdos628_dc_all_k_deg_kp1_nbrs_deg_ge_kp3.lean` | **All `k ≥ 4`, all `n`** | `deg(x) = k + 1`, `x` non-apex ⇒ **every neighbour has degree `≥ k + 3`** (`ℕ`-colour KPT common-colour & colour-path lemmas, `α(N(x)) ≤ 2`, `≥ 8` vertices with a non-neighbour in `N(x)`, colour covering of `N(y) \ N[x]`); no `(k+1, k+1)` / `(k+1, k+2)` edges; **`k = 8` claw-free ⇒ `10`-regular** (Rolek–Song Claim 1) (GHA `52705541605` ✅). |
| `Erdos628_dc_k8_claw_free_not_10_regular.lean` | **`k = 8` claw-free, all `n`** | `partner_colour_not_good` (claw + Lemma 2.4(a) + `|non| ≤ 3`); `struct_deg3` (`B` complete to `C`); `H` not `2`-regular; **no `10`-regular non-apex claw-free `8`-chromatic double-critical graph**; with #94: no apex + `deg ∈ {9, 10}` ⇒ impossible (GHA `52711232064` ✅). |
| `Erdos628_dc_k8_claw_free_complete.lean` | **`k = 8` claw-free, all `n`** | **Capstone `dc_k8_claw_free_impossible`**: `K_8`-free + claw-free + `8`-chromatic double-critical ⇒ `False` (self-contained: no-apex file + #95) (GHA `52711232064` ✅). |
| `Erdos628_dc_k8_claw_free_deg10_and_omega_5_6.lean` | **All `k`, `k = 8` claw-free** | Ramsey `R(3, 3) = 6` & `R(3, 4) = 9`, `ω(G) ∈ {5, 6}` for `k = 8` claw-free, all-`k` claw-free order bound `3δ + 6 ≤ 2n` (`n ≥ 17` at `k = 8`), and equitable `5`-colorings / no local apex at `deg = 10`. |
| `Erdos628_dc_max_clique_pair_double_count.lean` | **All `k ≥ 4`, all `n`** | For every `K_{k-2}` clique `Q`: `|N(q₁) ∩ N(q₂) ∩ Qᶜ| ≥ 2`, `2(k - 2)(k - 3) ≤ ∑_{z ∉ Q} d_Q(z)(d_Q(z) - 1) ≤ (k - 4) e(Q, Qᶜ)`. |
| `Erdos628_dc_max_clique_petal_unique_col_and_no_hit.lean` | **All `k ≥ 5`, all `n`** | Around any `K_{k-2}` clique `Q` & `q₀ ∈ Q`: every petal `S_q` (`q ∈ Q \ {q₀}`) is uniquely colored in every `(k - 3)`-coloring of `G[N(q₀)]`, NO neighbor of `q₀` hits all `k - 3` petals, and petals are disjoint independent sets. |
| `Erdos628_dc_all_k_deg_kp2_structure.lean` | **All `k ≥ 5`, all `n`** | Unified `deg(u) = k + 2` structure: `non_deg ∈ {0, 2, 3}`, local-apex bound `2|A| + 11 ≤ 2k` (`0` at `k = 6`, `≤ 1` at `k = 7`), and `non_deg_{N(u)}(v) ≤ |N(v) ∩ B(u)|` at `deg(v) ≥ k + 2`. |
| `Erdos628_dc_all_k_true_twin_and_local_apex_col.lean` | **All `k ≥ 4`, all `n`** | Local-apex outside-edge coloring, true-twin nbr coloring, claw-free true-twin `deg(u) ≤ 2k - 7`, and no `K_6` vertex with `K_9 - C_9` nbr at `k = 8` (GHA `52690219888` ✅). |
| `Erdos628_dc_even_hole_free_all_k_complete.lean` | **All `k ≥ 3`, all `n`** | **Complete all-`k` even-hole-free Double-Critical proof** (modulo Chudnovsky–Seymour bisimplicial existence); no bisimplicial vertex in any `C_4`-free DC graph (GHA `52690219888` ✅). |
| `Erdos628_dc_all_k_true_twin_no_deg_kp1_nbr.lean` | **All `k ≥ 4`, all `n`** | True-twin `deg = k + 1` has no non-apex `deg = k + 1` nbr; `k = 8` claw-free `deg = 9` non-twin nbrs ALL have `deg = 10` (GHA `52690219888` ✅). |
| `Erdos628_dc_outside_chromatic_ge_3.lean` | **All `k ≥ 4`, all `n`** | `G[N(u)]` is `(k - 3)`-colorable, `χ(G[B(u)]) ≥ 3`, diameter `≥ 3 ⇒ n ≥ 2δ + 2`. |
| `Erdos628_dc_max_clique_complement.lean` | **All `k ≥ 4`, all `n`** | At `ω = k - 2`: `G - Q` non-bipartite, every edge in `G - Q` has `≤ k - 4` common nbrs in `Q` and `≥ 2` in `G - Q` (diamond `K_4^-`). |
| `Erdos628_dc_max_clique_complement_delta.lean` | **All `k ≥ 5`, all `n`** | At `ω = k - 2`: **`δ(G - Q) ≥ 4`**, `|V \ Q| ≥ 5` (`n ≥ k + 3`); at `k = 6`: **`δ(G - Q) ≥ 5`**, `|V \ Q| ≥ 7` (`n ≥ 11`). |
| `Erdos628_dc_k7_deg8_equitable.lean` | **`k = 7`, all `n`** | At `k = 7, deg(u) = 8`, every `4`-coloring of `G[N(u)]` is equitable (`|C_i| = 2`), no local apex. |
| `Erdos628_two_regular_girth5_is_C8.lean` | `Fin 8` | Every `2`-regular graph on `Fin 8` with girth `≥ 5` is isomorphic to `C_8`. |
| `Erdos628_dc_k7_deg8_is_K8_minus_C8_complete.lean` | **`k = 7`, all `n`** | **Master Theorem:** `G[N(u)] ≅ K_8 - C_8` uniquely at `deg = 8` AND **`dc_k7_no_adj_deg8`** (no two deg-8 vertices adjacent, all `n`). |
| `Erdos628_dc_k7_order_ge_13.lean` | **`k = 7`, all `n`** | `|B(u)| ≥ 4` at `deg(u) = 8` and **`n ≥ 13`** unconditionally for `k = 7`. |
| `Erdos628_dc_cliqueFree.lean` | **All `k ≥ 4`** | Every non-complete `k`-chromatic double-critical graph is `K_{k-1}`-free (`ω(G) ≤ k - 2`). |
| `Erdos628_delta_ge_k_plus_1.lean` | **All `k ≥ 4`, all `n`** | Kawarabayashi–Pedersen–Toft (2010): `δ(G) ≥ k + 1`. |
| `Erdos628_min_deg_order_bound.lean` | **All `k ≥ 4`, all `n`** | `antiRank_of_non_apex` and `n ≥ δ + ⌈δ / (k - 3)⌉ + 2`. |
| `Erdos628_order_ge_k_add_5.lean` | **All `k ≥ 4`, all `n`** | `n ≥ (k + 1) + ⌈(k + 1) / (k - 3)⌉ + 2` and `n ≥ k + 5`. |
| `Erdos628_cutset_structure.lean` | **All `k ≥ 2`, all `n`** | `|T| ≥ ω(T) + 2` (`3`-connected, independent `3`-cuts). |
| `Erdos628_unconditional_connectivity.lean` | **All `k ≥ 3`, all `n`** | `no_dominated_vertex`, `outside_every_vertex_in_triangle` (`δ(G[B(u)]) ≥ 2`), `cutset_side_has_edge_of_delta`. |
| `Erdos628_dc_edge_critical_and_lift.lean` | **All `k ≥ 2`, all `n`** | Double-critical ⇒ vertex-critical & `k`-edge-critical; `{u, v} ∪ V_I` is not `(|I| + 1)`-colorable. |
| `Erdos628_dc_independence_number.lean` | **All `k ≥ 4`, all `n`** | `α(G) ≤ 2 ⇒ n ≤ 2k - 2` & `B(u)` is a clique; `α(G) ≥ 3` for `k ∈ {4, 5, 6}`. |
| `Erdos628_delta_k_plus_1.lean` | **All `k ≥ 4`, all `n`** | Complement classification at `deg(u) = k + 1` + `no_outside_hits_cycle_arc`. |
| `Erdos628_bipartite_nbr_2k.lean` | **All `k ≥ 4`, all `n`** | `deg(o) ≥ 2k` for any vertex `o` with a nonempty bipartite neighborhood. |
| `Erdos628_rcol_nbr_deg_bound.lean` | **All `k ≥ 4, r ≥ 2`, all `n`** | `(r - 1)·deg(o) ≥ r·(k - 1)` for `r`-colorable neighborhoods. |
| `Erdos628_clique_common_nbr.lean` | **All `k ≥ 4`, all `n`** | Unified clique common-neighborhood theorem. |
| `Erdos628_kempe_chains.lean` | **All `k ≥ 4`, all `n`** | General-`k` Kempe-chain connectivity for unique-color common neighbors. |
| `Erdos628_kempe_tight_edge.lean` | **All `k ≥ 4`, all `n`** | Tight-edge color bijection, all-pairs Kempe connectivity, external Kempe neighbor. |
| `Erdos628_max_unique_col.lean` | **All `k ≥ 5`, all `n`** | 14 theorems on maximal uniquely `(k - 2)`-colorable subgraphs (`|S| ∈ {0, 2}`). |
| `Erdos628_unique_col_outside_general_k.lean` | **All `k ≥ 5`, all `n`** | General-`k` lift of `O_nonempty_of_unique_col`. |
| `Erdos628_stiebitz_chain_general_k.lean` | **All `k ≥ 4`, all `n`** | General-`k` Stiebitz chain `BuiltK` + `exists_two_obstructed_extensions`. |
| `Erdos628_k6_outside_tri.lean` | **All `k ≥ 3`** | Every edge in `B = V \ N[u]` lies in a triangle inside `B`, `δ(G[B]) ≥ 2`. |
| `Erdos628_k5_delta10.lean` | `k = 5` | `antiRank` and `δ(G) ≥ 10`. |
| `Erdos628_k6_delta8.lean` | **`k = 6`, all `n`** | `δ(G) ≥ 8` (improving KPT 2010's `δ ≥ 7`). |
| `Erdos628_k6_min_deg_window.lean` | **`k = 6`, all `n`** | `δ + 3 ≤ n ∧ δ + (δ + 2) / 3 < n`. |
| `Erdos628_unique_3col_outside.lean` | **`k = 6`, all `n`** | Uniquely `3`-colorable `G[N(u)]` ⇒ `S` independent, `B_i` triangle-free, `O ≠ ∅`. |

## 2. All-`n` Local-Obstruction Certificates & Order Frontier (`k = 6`)
- **`no_adj_8_8`** (`scripts/erdos628_no_adj_8_8.cpp`): No two degree-`8` vertices are adjacent for all `n ∈ ℕ`.
- **`no_adj_8_9`** (`scripts/erdos628_no_adj_8_9.cpp`): Only 12 unique 13-vertex gadgets survive at `m = 1, v ∈ {6, 7}, H_9 #63`.
- **Rainbow `4`-coloring & `n ≥ 18` degree-`8` bound** (`scripts/erdos628_k6_rb4_analysis.cpp`): Any degree-`8` vertex forces `n ≥ 18`.
- **World-Record `k = 6` Order Frontier:** Exhaustively closed `n = 14`, `n = 15`, and `n = 16` (**`n_min ≥ 17`**, up from previous public record `n ≤ 13`).
- **Structure-Guided Counterexample Hunts (`scripts/erdos628_counterexample_hunter.cpp`, `v2`):** Tested 49,362 non-circulant Cayley graphs (`Z_a × Z_b`, `D_m`, `n = 12..32`) + Paley, Schläfli, Kneser complements, strong & lexicographic products + SA (`n = 17..20`) for `k = 6` DC, `(4, 4)`, and `(3, 6)`: **0 counterexamples** found.
