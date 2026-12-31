# Shared problem checkouts (claims)

This is the cross-device, cross-account coordination system. **The authoritative registry is `coordination/claims/` on the remote default branch `main`, not a local checkout or a private chat.** Each numbered problem has at most one claim file named `erdos-<number>.json`. A claim protects the entire problem, including all variants, unless Teran explicitly authorizes a separate coordinated effort.

## Claim states

| State | Meaning | May an independent team start? |
| --- | --- | --- |
| Missing | No claim recorded yet | Only after checking old working directories/branches and publishing a claim |
| `active` | One named team owns the assignment; quota waits and offline periods are included | No |
| `reserved` | Existing work/assignment needs coordination before adoption | No, ask Teran or current worker |
| `released` | Previous team published a handoff or deliberately ended the assignment | Yes, after fresh status checks and a new confirmed claim |

A stale timestamp does not release a claim. If a claim looks abandoned, ask Teran or the identified team before changing it. Existing live compute/CI and previous assignments can predate this registry; inspect the problem README, `work/<number>/`, `config.json` exclusions, remote research/compute branches and handoffs before claiming an apparently unclaimed problem. Initial reservations are conservative blockers, not a statement that those jobs are currently executing.

## Acquire (before doing independent research)

1. Use a clean checkout separate from other running jobs. `git fetch origin`; confirm latest `origin/main`. Inspect the exact claim, e.g. `git show origin/main:coordination/claims/erdos-766.json` (a missing path means no recorded claim, not that it is safe). Check existing calls/branches and prior-art status.
2. If available, branch from latest `origin/main` in that clean checkout (for example `git switch -c claim/erdos-<n>-<team> origin/main`). Fill the [claim template](claim-template.json) in `claims/erdos-<n>.json`, with a unique, non-sensitive team ID, tool/account/device aliases, UTC date, scope, and handoff pointer. Set `status` to `active`.
3. Stage **only** that exact claim file; review the staged diff; commit it. Publish non-forced using `git push origin HEAD:main`. Do not start research simply because the local commit succeeded.
4. If push rejects (someone pushed first), fetch origin again. **If the remote claim is now active/reserved by a different team, stop:** they won the race. Do not merge or overwrite the competing claim. If only unrelated files changed and the problem is still available, recreate your claim commit on the newer remote tip and retry. Do not force-push or blindly resolve a claim collision.
5. Fetch/read the claim again from `origin/main`; verify `status: active` and your exact `owner_team`. Only then begin independent research. Git's fast-forward check ensures two competing claims based on the same prior commit cannot both win when this protocol is followed.

## Quick check while working

From the assigned checkout, check the shared state **before starting, at substantial checkpoints (about every 30 minutes of active long-running work, or the next safe boundary), after resuming from a quota/device pause, before expensive new work, and before each commit/push**. These commands only fetch/read state; they do not merge changes into your working tree or interrupt jobs:

```bash
git fetch origin
git grep -E '"(status|owner_team|updated_at_utc)"' origin/main -- coordination/claims/
git log -15 --oneline origin/main -- coordination/claims/ erdosproblems/
# Replace 766 with your problem number, and inspect changed handoffs if relevant.
git show origin/main:coordination/claims/erdos-766.json
git log -8 --oneline origin/main -- erdosproblems/erdos-766/ coordination/claims/erdos-766.json
```

Check your own claim, read relevant changed handoffs, and investigate other teams' progress only when it bears on your work. If the claim is no longer yours, overlapping work appeared, or credible new results change the problem, pause and coordinate. Do not make noisy commits for unchanged checks, repeatedly poll during long computation, or touch someone else's checkout. Share complementary findings via short dated references in your own notes. Update the shared checkpoint and claim on actual progress, then let another worker resume without digging through chat logs.

## During research and handoff

- The team may include parent agent + delegated subagents. The coordinator owns the claim, assigns non-overlapping tasks, reviews and integrates results. Delegates share the team ID, never create competing problem claims. A different conversation/account is independent unless the coordinator explicitly delegates it.
- Use separate clean clones/worktrees of `main` (all work is pushed to `main`); never modify another running agent's checkout. Record a dated checkpoint in the problem folder and update your claim's `updated_at_utc`/`handoff` after useful milestones. Keep the claim active when waiting on quota, computation, or device availability.
- To finish, pause indefinitely, or transfer ownership intentionally: publish the actual research and handoff first, then set the claim `released` (or transfer explicitly with coordination and a fresh commit). Verify the claim change on remote. Leave the file for provenance/history; do not delete it.
- Reserved items may be adopted by the existing owner/team after coordination; independent workers must not assume the reservation is free. For a disputed claim, resume only after Teran chooses ownership.

This is a Git-based **cooperative** lock. It protects agents following the protocol across devices and accounts; it does not automatically stop old swarm versions or tools that ignore these instructions. The live swarm and CI paths remain unchanged. Existing automations should adopt this protocol before launching new independent work.

No private user account identifiers, credentials, local paths or conversation exports belong in public claim records. Use descriptive aliases only.
