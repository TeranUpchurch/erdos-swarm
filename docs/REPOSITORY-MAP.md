# Repository map and archive migration guide

This is the practical navigation and compatibility reference for agents using different accounts, devices, checkouts and AI tools. The [problem index](../erdosproblems/README.md) is the first place to find previous work; `main`'s [claim registry](../coordination/claims/) is the authority for ownership. Fetch the latest remote before relying on either.

## Where to look

| Material | Canonical location | What changed / compatibility |
| --- | --- | --- |
| Organized research for a numbered problem | [`erdosproblems/`](../erdosproblems/README.md) → `erdos-<number>/` | Earlier scattered research was archived here on December 30. One numbered folder across accounts; source/context retained. |
| Latest proof drafts, notes, prior art and handoff | `erdosproblems/erdos-<number>/{partial,notes,prior_art,checkpoint}.md` (when present) | Start with that problem's README. Some earlier imports preserve source-specific `notes/`, `compute/`, `experiments/` or Lean subfolders; follow the README instead of guessing. |
| Live swarm work, statement, status and legacy scripts | [`work/`](../work/) → `<number>/` | **Not relocated.** A copy in the archive does not make these files obsolete. `swarm.py`, `check.py`, existing handoffs and CI can still rely on these paths. |
| Active compute/Lean and CI configuration | [`scripts/`](../scripts/), [`work/628/`](../work/628/), [workflows](../.github/workflows/) | **Not relocated.** On December 30 the old compute/research branches were brought onto `main` at their original paths; branch-triggered workflows now run by hand (`gh workflow run <file>.yml --ref main`). Verify job owner and claim before even considering a change. |
| Desktop screening/attempt history | [`RESULTS.md`](../RESULTS.md) | Historical swarm log, including attempts without a proof or archive folder. |
| Shared exploratory lists and triage | [`erdosproblems/_triage/`](../erdosproblems/_triage/README.md) | Former cross-problem records now live together here; dates and source attributions retained. |
| Unnumbered exploratory notebooks | [`erdosproblems/_misc-notebooks/`](../erdosproblems/_misc-notebooks/README.md) | Kept independent until an exact numbered match is verified. |
| Existing swarm configuration, prompts, handoff, state and lessons | [`config.json`](../config.json), [`prompts/`](../prompts/), [`HANDOFF-next-problem.md`](../HANDOFF-next-problem.md), [`state/`](../state/), [`LESSONS.md`](../LESSONS.md) | **Not relocated.** Historical and active automation references still use these paths. |
| Shared agent coordination | [`AGENTS.md`](../AGENTS.md), [`coordination/`](../coordination/README.md) | One cooperative problem claim per team; Claude/Gemini entry points link to the same instructions. |

## Explicit redirects / cleanup log

- **#835 archival script copies (December 30, 2026):** 34 files in `erdosproblems/erdos-835/scripts/notes-scripts/` were exactly identical byte for byte to their namesakes in `erdosproblems/erdos-835/scripts/scratch/`. The redundant copies were removed from the archive; [the old directory's redirect manifest](../erdosproblems/erdos-835/scripts/notes-scripts/README.md) maps every file and preserves its verified hash. Use `scripts/scratch/<same filename>` for those files. [Scripts overview](../erdosproblems/erdos-835/scripts/README.md). No unique file or active working copy was removed. A short-lived shared maintenance claim prevented new independent assignments during this change.
- **Problem index:** previously split into overlapping source tables; now one numerically sorted row per problem, with provenance and status preserved. Links and underlying research folders remain identical.
- **Earlier archives:** the OpenAI Codex #568/#766 work and other accounts' Claude/Codex material are under their numbered folders; use the checkpoints first. `work/<number>/` remains the live/legacy source where present.

## Before relocating or deleting anything

1. Fetch remote state. Inspect active or reserved problem claims, CI/worktree references and the latest checkpoints. An absent claim alone is not proof that a job is inactive.
2. Use an isolated clean checkout and a published maintenance claim for the affected problem if a path within its archive will change; release it after publishing the cleanup. Never alter a live checkout, a reserved problem, a running compute path, an unverified branch or unique output.
3. For a duplicate, verify exact content hashes; preserve the canonical copy and any execution/provenance context. For a move, verify every reference and write an explicit old-path → new-path mapping here or in a redirect README at the old directory. Do not rewrite mathematical content as part of file organization.
4. Stage the scoped changes only. Verify the staged diff and links, fetch again, and push non-forced. Stop if an overlapping change arrives.

Do not treat this guide as a mechanism to delete any folder named `work`, `scratch`, `notes`, or `state`. Some files are intentionally duplicated across the active and archive views for reproducibility; leave them until the owning team confirms a safe migration.
