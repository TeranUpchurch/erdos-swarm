# Prior art for Erdős Problem 558

## verdict
open

## evidence
- The exact statement asks for R_k(K_{s,t}) with no restriction on k, s or t. I found no source that claims to determine it for all parameters.
- https://erdosledger.com/problems/558: status Open ('The full question remains open'). Every claim listed there is a special case or a bound.
- Plasma-ai claim page (https://raw.githubusercontent.com/plasma-ai/erdos/main/wiki/problems/ramsey_theory/E0558/claims/1999_07_01_alon_ronyai_szabo.md): Alon-Ronyai-Szabo gives R_k(K_{3,3}) = (1+o(1))k^3, only s=t=3. Other cases are order of magnitude only.
- formal-conjectures FormalConjectures/ErdosProblems/558.lean: tagged 'research open'. It asks for the exact least m for all k, s, t >= 1.
- lefttosolve2/open-math-agents PR 338311 diff (merged 2026-12-23): upper bound R <= (2t+2^t s)k^t, a matching-order lower bound when s >= (t-1)!+1, hence Theta(k^t) in that range. This is not a determination. The diff also removes a main assembly theorem and K_{2,2}/K_{3,3} asymptotics that were present in that file before.
- lefttosolve2 PR 177514 (open, unreviewed): the description mentions double-counting upper bounds and norm-colouring lower bounds. The portion of its diff I read did not show the theorem statement.
- Web searches, including for December 2026 announcements, returned no paper settling the general question.

## not checked
- erdosproblems.com, not opened per the rules, so its current comments and any reservation there are unknown.
- Primary texts of Alon-Ronyai-Szabo (1999), Lazebnik-Mubayi, Lazebnik-Woldar, Chung-Graham, Axenovich-Furedi-Mubayi and Li-Lin. Their bounds are quoted from secondary pages or the ledger.
- The exact propositions proved in the lefttosolve2 PRs: OMAStatements/S_erdos_558.lean returned 404 at the path I guessed. Most of those PRs were not opened, nothing was compiled, and PR 177514's diff was only partly read.
- The Zenodo records (Kawane, Kirtchakov), the omar7550 paper, the theslyprofessor and vibemathing repos, and the Erdos Problem a Day report were not opened. Their claims are all special cases going by their titles or the ledger summary.
- I did not independently verify any claimed computation, such as R_3(K_{2,3}) = 20 or R_5(K_{2,3}) >= 43.

## known results
- Order of magnitude: R_k(K_{s,t}) = Theta(k^t) for s >= (t-1)!+1 (norm-graph constructions, Alon-Ronyai-Szabo).
- R_k(K_{3,3}) = (1+o(1))k^3 (Alon-Ronyai-Szabo 1999).
- K_{2,2}: k^2+2 <= R_k(C_4) <= k^2+k+1 for prime powers k (lower bound Lazebnik-Woldar for odd q, extended to even q by others). Li-Lin: R_k(C_4) <= k^2+k-1 for even k >= 6 (from the ledger).
- K_{2,t+1}: tk^2+1 <= R_k <= tk^2+k+2 for k and t powers of the same prime (lower bound Lazebnik-Mubayi, upper bound Chung-Graham). A 2026 claim sharpens the upper bound to tk^2+k+1 (omar7550, also a Lean repo), unreviewed.
- Small cases, claimed and unreviewed: 20 <= R_3(K_{2,3}) <= 22, claimed equal to 20 (Kawane, Zenodo). R_5(K_{2,3}) >= 43 (Kirtchakov, Zenodo).

## failed approaches
- Degree counting with Kovari-Sos-Turan gives O(k^t) upper bounds. The leading constant and lower-order terms are not matched by constructions in general.
- Algebraic norm-graph colourings give matching orders only when s >= (t-1)!+1. Outside that range, for example K_{4,4}, even the order of the extremal number is unknown.
- Taranchuk's arXiv 2411.14364, a claimed new lower bound for K_{2,t+1}, was withdrawn because the result was already due to Lazebnik-Mubayi.

## tractability
1

## attack
Do not attempt the full problem. An exact determination for all k, s and t includes hard finite Ramsey values, and even the order of growth for s=t=4 is tied to the open Zarankiewicz problem. The realistic targets are narrow side results, which would not resolve #558. One example is closing the O(k) gap between tk^2+1 and tk^2+k+1 for K_{2,t+1}, or for C_4. The obstacle there is that an extremal colouring needs nearly every colour class to be an almost extremal K_{2,t+1}-free graph, all decomposing K_n together. Degree and eigenvalue counting remove only constant-size slack. Another is small exact values such as R_3(K_{2,3}) by SAT with symmetry breaking, but this is already claimed.
