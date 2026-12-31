# Erdős swarm

Picks Erdős problems nobody has answered or claimed, tries them, has the proofs refereed, and repeats.

**AI agents: read [AGENTS.md](AGENTS.md) first** (where work goes; no AI credit in commits).

**Everything here is AI-generated and unverified.** A file called a proof or a candidate is not a solution until a human expert or Lean has checked it. See [RESULTS.md](RESULTS.md) for every problem tried, including the failures.

- [`erdosproblems/erdos-<n>/`](erdosproblems/README.md): the organized record, one folder per problem, from every account's work
- `RESULTS.md`: one line per problem the swarm tried
- `work/<n>/`: the swarm's working area: prior art, notes, dead ends, partial results and referee reports
- `candidates/`: proofs two AI referees could not break

Problem statements are by T. F. Bloom, [erdosproblems.com](https://www.erdosproblems.com), via [Erdős Ledger](https://erdosledger.com).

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
