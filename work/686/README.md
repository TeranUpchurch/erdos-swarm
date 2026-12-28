# Erdős Problem #686 — Kernel-Verified Lean 4 Impossibility Suite

> **Problem (Erdős #686):** Can every integer $N \ge 2$ be written as
> $$N = \frac{\prod_{i=1}^{k}(m+i)}{\prod_{i=1}^{k}(n+i)}$$
> for some $k \ge 2$ and integers $n \ge 0$, $m \ge n + k$?

All non-squares ($k=2$, Pell equation) and all squares $r^2$ with $r \equiv 2 \pmod 4$, $r \ge 6$ ($k=2$) are known to be representable. The five smallest open squares are **$N \in \{4, 25, 49, 64, 81\}$**.

## Kernel-Verified Lean 4 Results (17 Theorems, 11 New)

Every file below is **self-contained** (pinned against `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`), uses **zero `sorry`**, **zero `native_decide`**, and **zero `rpow`**, and depends strictly on the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

| File | Length `k` | Open Squares Ruled Out | New vs. Literature | Method |
|---|---|---|---|---|
| `Erdos686_k6.lean` | `k = 6` | `4, 25, 49, 64, 81` | **`25, 49, 81` (new)** | Pure-`ℤ` Kovač bound (`Y < 95t`) + kernel monotonic sweep |
| `Erdos686_k8.lean` | `k = 8` | `4, 25, 49, 64, 81` | **`49, 64, 81` (new)** | Pure-`ℤ` Kovač identity (`G₈² - H₈ = 4096 X²`, `n ≤ 91`) + kernel sweep |
| `Erdos686_k10_N4.lean` | `k = 10` | `4` | **`4` (new)** | Pure-`ℤ` Kovač bound (`n ≤ 81,119`) + 82 chunked kernel sweeps |
| `Erdos686_k10_N25.lean` | `k = 10` | `25` | **`25` (new)** | Pure-`ℤ` Kovač bound (`n ≤ 202,807`) + 203 chunked kernel sweeps |
| `Erdos686_k12.lean` | `k = 12` | `4, 25, 49, 64, 81` | **`49, 64, 81` (new)** | Pure-`ℤ` Kovač bound (`n ≤ 2,230`) + 14 chunked kernel sweeps |

*(Previously ruled out in literature: `k = 2, 3, 4` for `{4, 25, 49, 64, 81}`; `k = 6` for `{4, 64}`; `k = 8, 12` for `{4, 25}` by IRAMBONA, Oct 2026.)*

## Computational Sweeps (Zero Hits)
- Exhaustive C++20 + GMP search across `N ∈ {4, 25, 49, 64, 81, 121, 144, 169}`, `k = 3..300`, `m ≤ 3.2 × 10⁷`: **0 hits** (~10 billion candidates; self-tested on `N = 9, k = 3` and `N = 16, k = 3`).
- Segmented prime-gap C++20 + GMP search across `N ∈ {4, 25, 49, 64, 81}`, odd `k ≥ 5` and even `k ≥ 14`: **0 hits** across `14 × 10⁸` (`m ≤ 1.4 × 10⁹`).

## Reproduce Locally
```bash
git clone --filter=blob:none https://github.com/google-deepmind/formal-conjectures /tmp/fc
git -C /tmp/fc checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
cd /tmp/fc && lake exe cache get
lake env lean /path/to/work/686/Erdos686_k6.lean
```
