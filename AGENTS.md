# Read this first (all AI agents)

These repository-level rules apply to Claude Code, Codex/ChatGPT, Gemini/Antigravity, and any other research agent. Teran uses multiple AI accounts on multiple devices. You are one participant in a shared research project: do not assume you own the checkout, the problem, the machine, the account's quota, or the latest branch. Read the [coordination protocol](coordination/README.md) before starting independent research.

## Start-of-work checklist (required)

1. Check the current branch and `git status --short --branch` before changing files. Do not discard, reset, stash, or move someone else's changes. If the worktree is shared or dirty, use your own clean clone or worktree of `main` instead of disturbing another running job.
2. Fetch `origin` and inspect current `origin/main`, the [problem index](erdosproblems/README.md), and the problem's README, checkpoint, and notes. Do not trust an old local checkout or stale chat alone.
3. Check the remote [claim registry](coordination/claims/). Do not work independently on a problem marked `active` or `reserved` by another team. If the state or ownership is unclear, stop and coordinate with Teran or pick another problem. Re-check upstream status (`python check.py <number>` where supported) before beginning a new attempt.
4. Claim an available problem using the [claim protocol](coordination/README.md): publish the claim-only commit non-forced to `main` and verify that the claim on `origin/main` belongs to your team. **Do not start independent research until this succeeds.** If a competing claim appears, yield rather than overwrite.
5. Collaborating subagents under a coordinating agent may share that team's claim. The coordinator assigns non-overlapping tasks and integrates results; subagents do not independently take or release the same claim. Separate accounts or independent conversations must not assume they are on the same team.

Before selecting a new problem, consult its entry in the [Erdős problem encyclopedia](encyclopedia/README.md), including source-specific statuses and linked proof/partial-proof records. The encyclopedia is a dated starting point, not a live clearance or a replacement for the claim protocol and current source checks. When research finds a useful primary proof, partial result, correction, withdrawal or review, add its link, scope, provenance and verification state to `encyclopedia/resources.json` and regenerate the affected encyclopedia pages as described there. Preserve conflicting evidence; never mark a problem verified merely because a claim, formal statement, or unchecked proof exists.

## Periodic cross-agent check (required while working)

Do not treat the start-of-work check as a one-time exercise. While actively researching, fetch `origin` and review shared state at each substantial checkpoint (roughly every 30 minutes for long-running work, or the next safe opportunity), when returning after a quota reset/device disconnect, before beginning an expensive new search/compute run, and before committing or pushing. Read the latest claims and relevant recent remote commits using the [quick-check commands](coordination/README.md#quick-check-while-working). Do not interrupt a running computation merely to poll or wake idle sessions just to check.

- Re-verify your team's claim and watch for new work affecting the same problem or exact technique. If another team has taken over, released, changed scope, or reports a possible solution, pause the overlapping work and reconcile the evidence before proceeding. Don't continue a stale branch simply because it previously had a claim.
- Read concise checkpoint/proof updates for relevant problems, not every other agent's whole history. Use new results when applicable, record their source, and skip superseded/disproven approaches. If nothing relevant changed, carry on without creating a commit or notification merely to say you checked.
- If you find something useful to another active team, add a short, dated cross-reference to your own problem's notes or checkpoint and link that team's problem/claim. Do not edit their active proof or claim without coordination. If you need simultaneous work on their problem, have the existing coordinator delegate you under the same team ID or ask Teran to assign ownership.
- On a useful milestone, publish the smallest coherent proof/code/notes change and a current checkpoint; update your claim timestamp and handoff. Batch trivial changes rather than committing every thought. Before publishing a new proof claim re-check upstream status/novelty and distinguish verification of a formal statement from verification of the original question.
- If remote access is unavailable, do not acquire a new claim or publish an ownership change offline. Existing teams may safely continue non-overlapping local work under their already confirmed claim, but must recheck remote state as soon as connectivity returns and before pushing.

## Where work goes

Read [the repository map and migration guide](docs/REPOSITORY-MAP.md) for existing archive locations, compatibility paths, and explicit redirects. If a path has moved, follow that map rather than recreating duplicate files. For cleanup or moves, use an isolated checkout, protect affected archives with a temporary maintenance claim, verify duplicate bytes and all references, record the old/new paths, and release the claim promptly. Never clean active or reserved folders without the owning team's coordination.

- **One folder per problem: `erdosproblems/erdos-<number>/`**, for example [#568](erdosproblems/erdos-568/README.md) or [#766](erdosproblems/erdos-766/README.md). Create it if missing; otherwise extend it without overwriting existing contributions.
- Each substantive research folder contains:
  - `README.md`: **Status:** line, concise topic and evidence, contributor/source attribution (non-sensitive tool/account/device alias and date), links to files, and **Resume:** pointer.
  - `partial.md`: precise statements, proof drafts and partial results; distinguish checked from conjectural arguments.
  - `notes.md`: progress, failed approaches, limitations and next ideas.
  - `prior_art.md`: dated searches, sources/links, known results, and what remains unverified.
  - `checkpoint.md`: practical dated handoff (latest results, unresolved steps, exact files to read, promising next step and verification status).
  - `scripts/`, `lean/`, and optionally `data/` or `contributions/`: scoped reproducible research artifacts where needed, or README links to existing live paths.
- When different workers have overlapping contributions, preserve both. Add a clearly named contribution file (`contributions/<date>-<team>-<topic>.md`) and link it rather than replacing another proof or note. Deduplicate only byte-identical material or verified equivalent content, retaining provenance.
- Update the relevant entry in [`erdosproblems/README.md`](erdosproblems/README.md) when useful progress is archived; do not rewrite other accounts' rows.
- `work/<number>/` is the swarm's working area (`swarm.py`), and the #628 Lean CI runs from `work/628/`. Don't move or delete it, or disturb running jobs. When progress is ready, archive the relevant latest research files under `erdosproblems/erdos-<number>/` without interrupting jobs.
- Never commit credentials, private conversation exports, raw agent logs, local user-folder paths, downloaded third-party repositories, paywalled papers or large binaries. Source attribution is not the same as posting personal email addresses or account credentials.

## Shared Git and claim hygiene

- **Everything goes on `main`.** Commit to `main` and push to `main` (non-forced); don't create long-lived remote branches. A short-lived local branch is fine, but put its commits on `main` before you finish. Use a clean clone or worktree for substantial changes. Stage explicit files only; avoid `git add .` in a shared or dirty checkout. Inspect staged diff, preserve unrelated changes, and run appropriate checks.
- Commit useful verified milestones frequently. Push only when authorized; never force-push, reset shared history, or overwrite another account's research. If a push is rejected, fetch latest `origin/main` and inspect conflicts. Reapply only your scoped changes on top of the remote; do not resolve an ownership or proof conflict by blindly choosing your version.
- Keep your claim active through normal quota pauses/offline windows. A timestamp alone is not permission to steal a claim. At a useful checkpoint update its timestamp and handoff link; on deliberate release or transfer, first publish the research checkpoint, then update claim status and verify remote. An abandoned or ambiguous claim requires explicit coordination, not automatic expiration.
- Never use another account's quotas, credentials, paid credits, or access without authorization. A shared repo is not permission to post to external proof trackers or communicate on Teran's behalf.

## Commits: no AI credit

- **Don't credit yourself in commits.** No `Co-Authored-By:` trailers, no "Generated with …" lines, no AI names in the author or message. Commits should show only the owner's GitHub account.
- Commit as `TeranUpchurch <163709431+TeranUpchurch@users.noreply.github.com>`, for example:
  `git -c user.name=TeranUpchurch -c user.email=163709431+TeranUpchurch@users.noreply.github.com commit ...`
- Run `git config core.hooksPath .githooks` once per clone. The hook in `.githooks/` removes AI co-author and "Generated with" lines automatically.
- Don't rewrite published history unless the owner asks.

## Other

- Don't post, claim or submit anything on other sites without the owner's go-ahead.
- Don't fetch erdosproblems.com: its robots.txt excludes AI agents. The swarm's other sources are listed in `README.md`.
- Everything here is AI-assisted and unverified unless Lean or a human expert has checked it. Say so in what you write.
