# Read this first (all AI agents)

These rules apply to every agent working in this repository: Claude, Codex/ChatGPT, Gemini/Antigravity or any other.

## Where work goes

- **One folder per problem: `erdosproblems/erdos-<number>/`**, for example `erdosproblems/erdos-644/`. Create it if it doesn't exist. If it does, add to it and keep other agents' files; don't overwrite them.
- Each folder has:
  - `README.md`: a **Status:** line, a few sentences on what was done, links to the files, and a **Resume:** pointer for whoever continues.
  - `partial.md`: proved results and proof drafts.
  - `notes.md`: progress, dead ends and next steps.
  - `prior_art.md`: sources checked and what they say.
  - Scripts and Lean files go in subfolders (`scripts/`, `lean/`), or the README links to where they run.
- Add or update the problem's row in [`erdosproblems/README.md`](erdosproblems/README.md).
- `work/<number>/` is the swarm's working area (`swarm.py`), and the #628 Lean CI runs from `work/628/`. Don't move or delete it. When work there reaches a result, copy the updated documents into `erdosproblems/erdos-<number>/`.
- Before starting a problem, read its `erdosproblems/erdos-<number>/` folder, and check that nobody has answered or claimed it: `python check.py <number>`.
- Never commit credentials, private conversation exports, raw agent logs, local user-folder paths, downloaded third-party repositories, paywalled papers or large binaries.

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
