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
| [#64](erdos-64/README.md) | cycles of power-of-2 length | Partial; search code and one staged Lean leaf |
| [#114](erdos-114/README.md) | lemniscate length | OMA reduction-tree leaves; not independently checked here |
| [#149](erdos-149/README.md) | — | Exploratory computation |
| [#167](erdos-167/README.md) | — | Exploratory computation |
| [#195](erdos-195/README.md) | monotone 4-APs in bijections ℕ→ℤ | Partial; ℤ case open; earlier scripts plus Codex notes |
| [#203](erdos-203/README.md) | — | Exploratory computation |
| [#458](erdos-458/README.md) | — | Exploratory computation |
| [#468](erdos-468/README.md) | — | Exploratory computation |
| [#611](erdos-611/README.md) | — | Closed upstream |
| [#628](erdos-628/README.md) | Erdős–Lovász Tihany | Active; 115/115 Lean files GREEN |
| [#810](erdos-810/README.md) | — | Exploratory computation |
| [#835](erdos-835/README.md) | Johnson graph chromatic number | Partial; k + 1 prime case open |
| [#901](erdos-901/README.md) | Property B, m(5) | Partial; 32/33 ≤ m(5) ≤ 51 |
| [#931](erdos-931/README.md) | — | Exploratory computation |
| [#938](erdos-938/README.md) | consecutive powerful numbers in AP | Triage only |
| [#1146](erdos-1146/README.md) | Schnirelmann density growth | Shared archive; OpenAI Codex work, cross-listed above |
