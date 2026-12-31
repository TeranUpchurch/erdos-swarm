# Erdős problem research

Organized snapshots of Teran’s ChatGPT/Codex and Claude Code research, imported on December 30, 2026 (Pacific time). The swarm’s original `work/<number>/` layout and research and compute branches are left intact. One folder per problem, with source attribution inside each README.

## ChatGPT / OpenAI Codex work

| Problem | Research snapshot | Status of this work |
| --- | --- | --- |
| [#195](erdos-195/README.md) | Monotone four-term arithmetic progressions in integer listings | Restricted results and finite searches; general problem unresolved |
| [#568](erdos-568/README.md) | Ramsey size-linear graphs | Partial results; general problem unresolved |
| [#766](erdos-766/README.md) | Fixed-pattern extremal-number monotonicity | Partial results; general problem unresolved |
| [#1146](erdos-1146/README.md) | Schnirelmann density growth and essential components | Partial reductions and finite checks; general problem unresolved |

Each directory preserves the latest recoverable research artifacts from the relevant conversations, including necessary pre-existing context from the swarm. Research for #195 and #1146 was initially copied in the Claude archive from the shared laptop; those identical files are retained in `notes/` without duplication and attributed to OpenAI Codex. The additional experiment sources and historical CI configurations are archived in their respective problem folders. These are AI-assisted research drafts, not independently checked proofs, claims of novelty, or submissions to a problem tracker.

For future additions, use `erdos-<number>/` with a README, proof drafts, notes, and prior-art references. Only include research artifacts intended for this public repo; do not include private conversation exports, credentials, raw agent logs, downloaded third-party repositories, or paywalled papers.

## Claude Code work (imported December 30, 2026)

Snapshots of the Claude Code research on this laptop, one folder per problem. Binaries, large outputs, downloaded papers, third-party statement files and raw logs are left out. Cross-problem triage notes from both workflows are in [`_triage/`](_triage/README.md) and some early exploratory notebooks in [`_misc-notebooks/`](_misc-notebooks/). Active compute stays where it runs (`work/628/` on `compute/tier2`, `compute/erdos901*`) and will be moved here as those runs finish.

| Problem | Topic | Status |
| --- | --- | --- |
| [#64](erdos-64/README.md) | cycles of power-of-2 length | Open; search programs and a staged Lean leaf |
| [#114](erdos-114/README.md) | length of polynomial lemniscates | Lean reduction tree, unchecked here; preprint claims the full inequality |
| [#149](erdos-149/README.md) | strong chromatic index | Open; exploratory computation only |
| [#167](erdos-167/README.md) | Tuza's conjecture on triangles | Open; exploratory computation only |
| [#195](erdos-195/README.md) | monotone 4-APs in bijections ℕ→ℤ | Partial; ℤ case open; earlier scripts plus Codex notes |
| [#203](erdos-203/README.md) | composite values of 2^k 3^l m + 1 | Open; exploratory computation only |
| [#458](erdos-458/README.md) | least common multiples across a prime gap | Open; exploratory computation only |
| [#468](erdos-468/README.md) | partial sums of divisors | Exploratory computation only; trackers disagree on status |
| [#611](erdos-611/README.md) | clique transversals | Part (i) solved upstream (answer no); exploratory script only |
| [#628](erdos-628/README.md) | Erdős–Lovász Tihany conjecture | Active; partial results (115 Lean files), unresolved |
| [#810](erdos-810/README.md) | rainbow four-cycles in dense graphs | Open; exploratory computation and negative findings |
| [#835](erdos-835/README.md) | chromatic number of J(2k,k) | Partial; k + 1 prime case open |
| [#901](erdos-901/README.md) | Property B, m(5) | Partial; 32 (33 claimed) ≤ m(5) ≤ 51 |
| [#931](erdos-931/README.md) | consecutive blocks with the same prime factors | Exploratory computation only |
| [#938](erdos-938/README.md) | consecutive powerful numbers in AP | Open; triage only |
| [#1146](erdos-1146/README.md) | Schnirelmann density growth | Shared archive; OpenAI Codex work, cross-listed above |

## Claude Code swarm work (desktop, imported December 30, 2026)

The swarm in this repo (`swarm.py`) ran on the desktop on 23–24 December 2026 and tried 122 problems. Each problem below got at least one real attempt: a folder with the latest `partial.md` (where there is one), `notes.md` and `prior_art.md`. Statements, scripts and status checks stay in `work/<number>/`. The swarm's #568 and #766 work is in those problems' folders above, and its #195 attempt is linked from [erdos-195](erdos-195/README.md). The other problems it looked at (already answered or claimed, or no line of attack) are listed in [RESULTS.md](../RESULTS.md).

| Problem | Topic | Status |
| --- | --- | --- |
| [#9](erdos-9/README.md) | odd numbers not of the form p + 2^k + 2^l | Attempted; no proved result |
| [#62](erdos-62/README.md) | common subgraphs of two graphs of chromatic number ℵ₁ | Partial results; problem open |
| [#85](erdos-85/README.md) | monotonicity of the minimum degree forcing a C₄ | Attempted; no proved result |
| [#103](erdos-103/README.md) | diameter-minimising unit-separated point sets | Attempted; no proved result |
| [#158](erdos-158/README.md) | B₂[2]-type sets and liminf of the counting function | Partial results; problem open |
| [#244](erdos-244/README.md) | density of p + ⌊C^k⌋ | Attempted; no proved result |
| [#334](erdos-334/README.md) | writing n as a sum of two smooth numbers | Partial results; problem open |
| [#359](erdos-359/README.md) | greedy sequences avoiding sums of consecutive terms | Partial results; problem open |
| [#377](erdos-377/README.md) | primes not dividing the central binomial coefficient | Attempted; no proved result |
| [#382](erdos-382/README.md) | intervals whose largest prime factor is repeated | Attempted; no proved result |
| [#410](erdos-410/README.md) | iterated sum-of-divisors growth | Attempted; no proved result |
| [#414](erdos-414/README.md) | orbits of n + τ(n) merging | Attempted; no proved result |
| [#422](erdos-422/README.md) | Hofstadter-type recurrence f(n − f(n−1)) + f(n − f(n−2)) | Partial results; problem open |
| [#452](erdos-452/README.md) | long intervals with many prime factors | Attempted; no proved result |
| [#454](erdos-454/README.md) | prime sums p_{n+i} + p_{n−i} | Attempted; no proved result |
| [#467](erdos-467/README.md) | covering residues with two prime classes | Attempted; no proved result |
| [#531](erdos-531/README.md) | Folkman numbers for subset sums | Attempted; no proved result |
| [#567](erdos-567/README.md) | Ramsey size-linearity of Q₃, K₃,₃ and H₅ | Partial results; problem open |
| [#589](erdos-589/README.md) | no-three-on-a-line subsets | Attempted; no proved result |
| [#600](erdos-600/README.md) | edges in many triangles | Attempted; no proved result |
| [#644](erdos-644/README.md) | local 2-point transversals of k-uniform families | Partial; f(k,9) ≤ 0.6925k (conjectured 2/3) |
| [#667](erdos-667/README.md) | cliques forced by local edge density | Attempted; no proved result |
| [#669](erdos-669/README.md) | lines through exactly k points | Attempted; no proved result |
| [#761](erdos-761/README.md) | dichromatic versus chromatic and cochromatic number | Partial results; problem open |
| [#930](erdos-930/README.md) | products of disjoint intervals that are perfect powers | Attempted; no proved result |
| [#1053](erdos-1053/README.md) | k-perfect numbers | Attempted; no proved result |
| [#1085](erdos-1085/README.md) | unit distances in ℝ^d | Attempted; no proved result |
| [#1094](erdos-1094/README.md) | least prime factor of binomial coefficients | Attempted; no proved result |
| [#1107](erdos-1107/README.md) | sums of r-powerful numbers | Attempted; no proved result |
| [#1113](erdos-1113/README.md) | Sierpiński numbers without finite covering sets | Attempted; no proved result |
| [#1159](erdos-1159/README.md) | blocking sets of bounded intersection in projective planes | Attempted; no proved result |
| [#1175](erdos-1175/README.md) | triangle-free subgraphs of large chromatic number | Partial results; problem open |
| [#1181](erdos-1181/README.md) | least prime not dividing a short product | Attempted; no proved result |
| [#1184](erdos-1184/README.md) | large prime factors in short intervals | Attempted; no proved result |
| [#1192](erdos-1192/README.md) | thin additive bases of order r | Attempted; no proved result |
| [#1203](erdos-1203/README.md) | ω(n + k) growth along shifts | Attempted; no proved result |
