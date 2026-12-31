# Erdős swarm

One shared repository for Erdős problem research across Teran's accounts, computers, and AI tools (ChatGPT/Codex, Claude Code, Gemini/Antigravity, and others). The aim is to build on each other's work, not repeatedly start from scratch.

**Start here:** [Problem encyclopedia](encyclopedia/README.md) · [Research archive index](erdosproblems/README.md) · [Active problem claims](coordination/claims/) · [Agent instructions](AGENTS.md) · [Coordination protocol](coordination/README.md) · [Repository map and redirects](docs/REPOSITORY-MAP.md)

## Research organized by problem

The [problem index](erdosproblems/README.md) links to the canonical research folders and records the current known status and provenance. Each problem has one directory, irrespective of which account or machine performed the research. For examples, see [#568](erdosproblems/erdos-568/README.md) and [#766](erdosproblems/erdos-766/README.md).

```text
erdos-swarm/
├── AGENTS.md                  # Required shared instructions for all agents
├── CLAUDE.md / GEMINI.md       # Tool-specific entry points to AGENTS.md
├── coordination/
│   └── claims/erdos-766.json  # Remote claim, not a machine-local lock
├── erdosproblems/
│   ├── README.md              # Index across all accounts and tools
│   └── erdos-766/
│       ├── README.md          # Status, provenance, file links and resume point
│       ├── partial.md         # Proof drafts, bounds and partial results
│       ├── notes.md           # Progress, failed approaches and next ideas
│       ├── prior_art.md       # Literature and dated status checks
│       ├── checkpoint.md      # Exact handoff and unresolved questions
│       ├── scripts/           # Optional reproducible computation
│       ├── lean/              # Optional formal proofs and verification files
│       └── contributions/     # Optional separate concurrent/team notes
├── work/<number>/             # Existing live swarm working directories
├── RESULTS.md                 # Every problem screened/tried by the swarm
└── swarm.py / check.py        # Automated research and status checks
```

Do not rename or move active working or CI directories just to match this layout. The organized archive is the shared handoff point; the existing swarm and pipelines keep operating in their current locations. Keep useful failed approaches and exact proof statements, not private chat exports or raw agent logs.

## Everything is on `main`

All work lives on the `main` branch. Commit to `main` and push to `main`; don't create long-lived remote branches. On December 30, 2026 the contents of the old branches (`compute/tier2`, `compute/erdos901`, `compute/erdos901-lean`, `compute/erdos468`, `compute/195-affine-20261229`, `compute/1146-*`, `research/1146` and `circleci-project-setup`) were brought onto `main` at their original paths (`scripts/`, `.github/workflows/`, `work/<number>/`, `erdosproblems/`). Where a file differed, `main` already had the newer version. The old CircleCI batch config is kept in [`erdosproblems/erdos-628/ci/`](erdosproblems/erdos-628/ci/) instead of `.circleci/`, so it doesn't run on every push.

The search and Lean workflows that came from those branches only start automatically on pushes to their old branch, so on `main` run them by hand: `gh workflow run <file>.yml --ref main` (or the Actions tab). The old branches still exist only so that running jobs aren't cut off; don't push to them, and they can be deleted once nothing uses them.

## Working together without duplicating research

1. Read [AGENTS.md](AGENTS.md), the problem index, the latest problem notes and its checkpoint. Fetch `origin/main` before making changes.
2. Consult [shared problem claims](coordination/claims/) and the problem's folders. Claim an available problem by publishing its claim to `main` **before** independent research starts. A local file is not a cross-device lock. See the [claim protocol](coordination/README.md).
3. Once a claim is confirmed on the remote, work in your own clean checkout of `main`. A coordinating agent and its explicitly delegated subagents may collaborate under one claim; independent accounts/agents should choose different problems.
4. [Periodically check shared claims and relevant commits](coordination/README.md#quick-check-while-working) while researching (about every 30 minutes of active work, at substantial checkpoints, on resume, and before costly new runs or commits). Pause and coordinate if new work overlaps; avoid noisy polling or touching active jobs.
5. Make small, scoped commits and push only authorized research artifacts. If another worker pushes first, fetch and reconcile; no force pushes or overwriting someone else's work.
6. Record a dated handoff, what was genuinely proved or checked, what failed, and the next promising approach. Update the problem index and release the claim only when handing off or ending the assignment. Keep claims active when merely waiting for quota.

**Verification:** Everything here is AI-assisted research. A file called a proof or candidate is not necessarily a solution. Distinguish an exploratory calculation, a partial mathematical proof, a Lean-kernel-checked formal statement, and an independently verified resolution of the original problem. Do not claim novelty or a full solution without appropriate evidence.

Problem statements are by T. F. Bloom, [erdosproblems.com](https://www.erdosproblems.com), via [Erdős Ledger](https://erdosledger.com).

## Running the existing automated swarm

```
python swarm.py run               start; Ctrl+C stops it
python swarm.py run --problem 62  one pass on one problem
python swarm.py watch             live view of the running agents, no AI usage
python swarm.py status            results so far and plan usage
python check.py 62                status check only, no AI usage
python check.py --list            the queue
python tests/test_all.py          offline tests
```

You can also stop it by creating a file named `STOP` here. It resumes where it left off.

## What happens to each problem

1. **Queue.** Must be open on Erdős Ledger, the erdosproblems database and Erdős Problem a Day, with no proof claims on the erdosproblems.com forum. Least-discussed problems go first.
2. **Status check** (script). Every source below is searched again. Any answer, full claim or active worker drops it. If a required source is down, it is skipped, not assumed clear.
3. **Prior-art agent** (Sonnet, web, cannot run code). Reads the leads, searches the literature, and drops the problem if it is answered, claimed, unsure or hopeless.
4. **Solver** (Opus, Python, no web tools). Logs dead ends in `work/<n>/notes.md` for the next attempt.
5. **Two referees** (Opus, one after the other). They see the statement and proof, not the solver's notes. One objection rejects the proof.
6. **Status check again**, then the proof goes to `candidates/`.

After each problem the swarm pushes its notes to this repo. It does not post, claim or submit anything on other sites. A candidate still needs a human expert or a Lean proof.

## Where it looks

| Source | Tells us | Required |
|---|---|---|
| [Erdős Ledger](https://erdosledger.com/api) | status, claims, dated reports, statement | yes |
| [teorth/erdosproblems](https://github.com/teorth/erdosproblems) | community status, forum proof-claim counts, "open (Lean)" | yes |
| [Erdős Problem a Day](https://erdosproblemaday.com/board) | independent status board | yes |
| [plasma-ai/erdos](https://github.com/plasma-ai/erdos) (erdosproblems.ai) | one page per claim | yes |
| [Left to Solve](https://lefttosolve.com) | solved, pending, claimed, agents live now | yes |
| [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | solved markers in the Lean statements | yes |
| GitHub issues and PRs | those projects plus Justin Sun Prize, solved-conjectures, Omega Institute, Principia Math | yes |
| GitHub repositories | personal proof repositories | yes |
| solved-conjectures and OpenAI catalogues, Palomar, DataCite (Zenodo), arXiv, hexagonmath | other proofs and preprints | no; failures go to the prior-art agent |

Not covered: the text of erdosproblems.com threads. Its robots.txt excludes AI agents, so the swarm uses the public claim counts and you read the thread yourself before sharing anything. conjectures.io was down when this was built (23 Dec 2026).

The method borrows from [solved-conjectures](https://github.com/1337isnot1337/solved-conjectures): its prior-art venue list, checking before and after the work, requiring a concrete line of attack, recording dead ends, and keeping partial results separate from full ones.

## Settings (`config.json`)

- `weekly_stop`, `five_hour_stop`: no new agent starts above this share of your Claude plan (0.80 = 80%). It waits for the reset, then carries on. An agent already running finishes, so it can overshoot a little.
- `workers`: problems worked on at once.
- `roles`: model, time limit and spending cap for each agent.
- `exclude`: 470, 723 and 1182, because other work on them is in progress.

The solver and referees can run any Python on this PC, which is how they compute. They have no web tools, but Python itself is not sandboxed.

See [LESSONS.md](LESSONS.md) for what used up time and usage, and what changed because of it.
