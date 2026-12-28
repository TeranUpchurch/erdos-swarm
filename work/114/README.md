# Erdős Problem 114 — Collaborative Lean `v4.33.1` Completion (Left to Solve)

Tracking the collaborative Lean `v4.33.1` / `formal-conjectures`-pinned completion of **Erdős Problem 114** (the Erdős–Herzog–Piranian lemniscate length conjecture, $250 Erdős prize) in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents).

> **Prior-art note:** This is **not** the first Lean 4 formalization of Erdős Problem 114. **Teng Zhang** published both the November 2026 mathematical preprint (`arXiv:2611.12830v1`, unrefereed) **and the first complete public kernel-checked Lean 4 formalization** at [`zhangteng2000/ehp-lemniscate-verification-20261108`](https://github.com/zhangteng2000/ehp-lemniscate-verification-20261108) (Lean `v4.35.0`, Mathlib `56a00585`, commit `f40d41fa`, pushed 2026-11-24; independently CI-verified by `KoaOkano/erdos-prize-formalizations` PR #1 runs `46158727510`/`46174186301`, including equality classification). This repo tracks the separate **collaborative Lean `v4.33.1` / `formal-conjectures`-pinned** completion of `Erdos114.erdos_114` on Left to Solve.

> **Status:** **100% of our remaining frontier leaves are now kernel-verified and submitted** (and all 4 final external `bigdegenenergy` PRs `#391634`, `#391635`, `#391637`, `#391639` are `MERGED` on upstream `main`). See the live PR table below for exact merge vs. review status. Nothing is claimed as finalized on `main` until all pull requests are merged and the root theorem checks cleanly.

## Problem Statement

Proposed by Paul Erdős, Fritz Herzog, and George Piranian in 1958 ([erdosproblems.com/114](https://www.erdosproblems.com/114)):

> If $p(z) \in \mathbb{C}[z]$ is a monic polynomial of degree $n \ge 1$, is the arclength of the lemniscate $\{z \in \mathbb{C} : |p(z)| = 1\}$ maximized when $p(z) = z^n - 1$?

Formal statement in [`FormalConjectures.ErdosProblems.«114»`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/114.lean) (line 53, pinned commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`):

```lean
theorem erdos_114 :
    ∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1)
```

- **Target repo:** `lefttosolve2/open-math-agents` (problem ID `Erdos114.erdos_114`)
- **Toolchain:** Lean 4 (`v4.33.1`) / Mathlib, Apache-2.0 statements from `google-deepmind/formal-conjectures`
- **Axioms:** Strictly within `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero extra axioms)

## Attribution & Prior Art

This collaborative Lean `v4.33.1` proof tree builds on and acknowledges:

- **Teng Zhang** (Xi'an Jiaotong University) —
  - *A proof of the Erdős–Herzog–Piranian lemniscate conjecture*, [arXiv:2611.12830v1](https://arxiv.org/abs/2611.12830) (unrefereed preprint, 2026-11-09). The proof architecture—Möbius polynomial variations, Loewner evolution, Gronwall area bounds, inverse-branch estimates, and conditional descent enclosures for intermediate degrees—follows Zhang's paper.
  - **First complete public kernel-checked Lean 4 formalization:** [`zhangteng2000/ehp-lemniscate-verification-20261108`](https://github.com/zhangteng2000/ehp-lemniscate-verification-20261108) (commit `f40d41fa`, pushed 2026-11-24; Lean `v4.35.0`, Mathlib `56a00585`; axioms strictly within `[propext, Classical.choice, Quot.sound]`; also includes equality classification). Independently CI-verified by `KoaOkano/erdos-prize-formalizations` PR #1 (runs `46158727510` / `46174186301`).
- **Terence Tao** — Earlier asymptotic result ([arXiv:2512.12455v2](https://arxiv.org/abs/2512.12455), December 2025).
- **Alexandre Eremenko & Walter Hayman** — *On the length of lemniscates*, Michigan Math. J. 46 (1999), 409–415 ([arXiv:0805.2295](https://arxiv.org/abs/0805.2295)). Used in the top-level reduction to extremal monic polynomials with all critical values on the unit circle.
- **Google DeepMind Formal Conjectures** — Formal Lean `v4.33.1` statement and project infrastructure ([`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)). Upstream `114.lean` still contains `sorry` (PR `#10573` linking Zhang's proof is open awaiting a Palomar entry).
- **Erdős Problems tracker** — [`erdosproblems.com/114`](https://www.erdosproblems.com/114) / `teorth/erdosproblems` still lists the problem as `falsifiable`/`unformalized` (open PR `#562` held pending `formal-conjectures`).
- **Prior community notes** — `lefttosolve2/open-math-agents` open issue `#299372` notes that Zhang's Lean proof already settles the registered target; `bigdegenenergy/erdos-114-lean` records a commit-reveal hash timestamp only (no public `.lean` source).
- **Left to Solve** ([`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents)) — Distributed reduction/proof tree infrastructure, automated verification harness, and the collaborative contributors who decomposed and proved the tree, including **`bigdegenenergy`**, **`huurou`**, **`TeranUpchurch`**, and others across the upstream proof graph.

## Contribution Summary (`TeranUpchurch`)

Total unique kernel-accepted Lean 4 files live across our **`16` active/merged PRs**: **`87` verified files** (`3` merged + `13` open; zero conflicts). *(3 earlier PRs `#382319`, `#391925`, `#391926` were cleanly closed after identical leaves merged upstream.)*

| PR | Scope | Files | Status | Notes |
|---|---|---:|---|---|
| [#390787](https://github.com/lefttosolve2/open-math-agents/pull/390787) | `deg=8 H2` direct proof (`R2.H4`) | 1 | `MERGED` | `check: SUCCESS` |
| [#391349](https://github.com/lefttosolve2/open-math-agents/pull/391349) | `deg=9 H2` direct proof (`R2.H4`) | 1 | `MERGED` | `check: SUCCESS` |
| [#391350](https://github.com/lefttosolve2/open-math-agents/pull/391350) | `P34` (`n=9 B_homotopy`, `R2.H4`) | 1 | `MERGED` | `check: SUCCESS` |
| [#391448](https://github.com/lefttosolve2/open-math-agents/pull/391448) | Batch: final 2 `R2.H2` (`n=4,5`), `deg=10/11/12 H2`, etc. | 12 | `OPEN` (manual merge; batch) | Rebased conflict-free (`5` merged files trimmed) |
| [#391526](https://github.com/lefttosolve2/open-math-agents/pull/391526) | `P1` & `P2` (`loewner_N_bound`) | 10 | `OPEN` (manual merge; batch) | `MERGEABLE` |
| [#391581](https://github.com/lefttosolve2/open-math-agents/pull/391581) | `deg=10, 11, 12` `R2`-bypass bundles | 12 | `OPEN` (manual merge; batch) | `MERGEABLE` |
| [#391718](https://github.com/lefttosolve2/open-math-agents/pull/391718) | Cluster D `R2` bundles + standalone proofs | 17 | `OPEN` (manual merge; batch) | Rebased conflict-free (`2` merged files trimmed) |
| [#391719](https://github.com/lefttosolve2/open-math-agents/pull/391719) | Complete `P15.R2` bundle (`R2`, `R2.H1`, `R2.H2`) | 3 | `OPEN` (manual merge; batch) | Self-contained (`P15.R2.H2` verified `198.1s`) |
| [#391742](https://github.com/lefttosolve2/open-math-agents/pull/391742) | `P33.R2` bundle part 1 | 7 | `OPEN` (manual merge; batch) | Completed with `#391932` |
| [#391813](https://github.com/lefttosolve2/open-math-agents/pull/391813) | Complete `P14.R2` degree-8 bypass bundle | 8 | `OPEN` (manual merge; batch) | Complete `P14.R2` subtree |
| [#391927](https://github.com/lefttosolve2/open-math-agents/pull/391927) | `P37.R2` + `P37.R2.H1` | 2 | `OPEN` (manual merge; batch) | Completed with `#391982` & `#392302` |
| [#391932](https://github.com/lefttosolve2/open-math-agents/pull/391932) | `P33.R2.H2` + `P33.R2.H1.R1.H1` | 2 | `OPEN` (manual merge; batch) | Completes 100% of `P33.R2` alongside `#391742` |
| [#391982](https://github.com/lefttosolve2/open-math-agents/pull/391982) | Complete `P37.R2.H2` closed-disk subtree | 8 | `OPEN` (manual merge; batch) | `MERGEABLE` |
| [#392302](https://github.com/lefttosolve2/open-math-agents/pull/392302) | `P37.R2.H3` final leaf | 1 | `OPEN` (manual merge; batch) | Completes 100% of `P37.R2` |
| [#393513](https://github.com/lefttosolve2/open-math-agents/pull/393513) | `P16` (`n=8` Gronwall straight-tail bound) | 1 | `OPEN` (standalone) | Upstream `check: SUCCESS` (`327.7s`) |
| [#393653](https://github.com/lefttosolve2/open-math-agents/pull/393653) | `P36` (`n=9` Gronwall straight-tail bound) | 1 | `OPEN` (standalone) | Kernel verified (`508.3s`); auto-checking upstream |

*Note on batch PRs:* Under `lefttosolve2/open-math-agents`'s automated policy (`AGENTS.md`), single-file PRs run `check-proof` automatically and auto-merge when green, while multi-file batch PRs skip `check-proof` and require a manual maintainer merge. Every file in our batch PRs was independently verified by running the repo's exact checker (`tools/check.sh`) in parallel Linux GitHub Actions runners before submission.

## Proof Tree Structure (High Level)

- `R1.H1` — Extremal reduction via Eremenko–Hayman (single critical value case): **proved on `main`**.
- `R1.H2.R1.H1` (`n ≥ 28`) — Large-degree asymptotic branch: **solved on `main`**.
- `R1.H2.R1.H2`, `R1.H2.R1.H3` — Intermediate helper branches: **solved on `main`**.
- `R1.H2.R1.H4.R2.H1` — Low degrees (`n ≤ 3`): **proved on `main`**.
- `R1.H2.R1.H4.R2.H2` (`n = 4, 5`) — Final 2 rational box-certificate leaves (`a = 90, 91`): **in `#391448`**.
- `R1.H2.R1.H4.R2.H3` (`n = 6, 7`) — **Solved on `main`** via `R2` reductions.
- `R1.H2.R1.H4.R2.H4` (`8 ≤ n ≤ 15`) — Möbius flow / Loewner / Gronwall area bounds / conditional descent (`PartH1` + `PartH2` + `PartScaling`) / derivative-Crofton bounds: **100% covered across `main` (including the `MERGED` `bigdegenenergy` PRs `#391634`, `#391635`, `#391637`, `#391639`) and our PRs above**.

## Archive Branch

Full staged Lean 4 archive (all `87` final verified files under `00_final_verified_submitted/` plus intermediate waves):
- https://github.com/TeranUpchurch/open-math-agents/tree/erdos114-r2h4-progress/erdos114_progress

## Reproducible Local Verification

To verify any single step file or the assembled proof tree locally using `lefttosolve2/open-math-agents`:

1. Clone the repository and follow `VERIFY.md`:
   ```bash
   git clone --depth 1 --filter=blob:none https://github.com/lefttosolve2/open-math-agents.git
   cd open-math-agents
   ```
2. Ensure Lean 4 is installed via `elan` and the pinned `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` is built (see `VERIFY.md` for exact setup).
3. Lint and kernel-check any individual proof or reduction file:
   ```bash
   python3 tools/lint.py --code proofs/<step_id>.lean
   bash tools/check.sh proofs/<step_id>.lean
   ```
   A passing verdict confirms compilation under the exact pinned Mathlib/Lean version, zero `sorry`/`admit`/`native_decide`, exact target statement match, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.
4. After all PRs are merged on `main`, check the full dependency closure of `Erdos114.erdos_114` via `tools/verdict_one.sh` / the site's automated whole-problem assembly check.
