# Erdős problem encyclopedia

This is a dated research index, not a verdict or a live task board. It brings together all numbered problems found in the community and Ledger snapshots, with separate source statuses and links to evidence. [Machine-readable records](problems.json) contain the same fields. The local [research archive](../erdosproblems/README.md) contains the swarm's own work.

The original [29 December open-problem screen](archive/erdos-open-2026-12-29.md) and its [interactive index](archive/erdos-index.html) are preserved as historical snapshots. Their counts, status claims and working links may be stale; use the current sources before making decisions.

Browse: [1–100](0001-0100.md) · [101–200](0101-0200.md) · [201–300](0201-0300.md) · [301–400](0301-0400.md) · [401–500](0401-0500.md) · [501–600](0501-0600.md) · [601–700](0601-0700.md) · [701–800](0701-0800.md) · [801–900](0801-0900.md) · [901–1000](0901-1000.md) · [1001–1100](1001-1100.md) · [1101–1200](1101-1200.md) · [1201–1300](1201-1300.md).

## Reading status and evidence

The community's status, informal status, formal proof marker, and statement-formalization marker are distinct. A formalized statement is not a proved statement; a Lean-checked statement may cover only a variant or may not yet have a checked correspondence with the original question. Ledger uses its own statuses, including open, partial, claimed, proved, disproved and independent. Sources can disagree. “Claimed” or a linked claim record is not verification; a claim record may itself be partial, withdrawn, rejected, conditional or a duplicate. A source saying “proved” is its report, not our independent review. Consult the linked proof, exact statement, provenance and review before classifying it as verified. Counts of forum claims are leads, not full-proof counts. Missing links or a zero count do not establish absence of a proof.

Community and Plasma revision IDs and snapshot date are recorded in [problems.json](problems.json). Ledger data is a dated API snapshot without a pinned revision. Plasma links point directly to individual result records; those records in turn provide sources, scopes and evidence. The community formal-evidence URL is included when present. Direct proof/partial-proof links known to swarm contributors live in [resources.json](resources.json). No exhaustive proof search has been performed for each of the 1,221 problems. The sources are not independent: Problem a Day mirrors the community database and several catalogues reuse material from one another.

[Ledger detail evidence](ledger-evidence.json) contains dated per-problem observations imported from 58 individual API records. Its links include papers and preprints, formalizations, code, and reports; a report link may be a discussion or finite computation rather than a proof. The Ledger's stated claim status and scope are attributed to Ledger, and have not all been checked against their primary sources. These individual observations are separate from the bulk snapshot and may disagree with it. They are not a comprehensive search of the source or independent mathematical review.

Attribution: structured community status fields are derived from [teorth/erdosproblems](https://github.com/teorth/erdosproblems), available under [Apache 2.0](https://github.com/teorth/erdosproblems/blob/main/LICENSE); Plasma record paths are linked from [plasma-ai/erdos](https://github.com/plasma-ai/erdos); Ledger statuses and topic labels come from [Erdős Ledger](https://erdosledger.com/). The generated files transform and combine source metadata and do not copy proof texts.

## Places to check

- [Community database](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml): structured statuses and formal links; revisions can diverge from the original problem author's assessment.
- [Erdős Ledger](https://erdosledger.com/): per-problem timelines and claims; check their stated scope, dates, and links.
- [Plasma open record](https://github.com/plasma-ai/erdos): problem and claim pages, evidence and claimed verification levels. Check the cited primary source and scope.
- [Problem a Day](https://erdosproblemaday.com/board): a dated mirror of the community data, plus its own submissions and research. It is not an independent status vote.
- [Left to Solve](https://lefttosolve.com/): Lean submissions, reviews and formal statements. Match the precise statement and check review state; a proof of a helper or variant is not a proof of the original problem.
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/main/FormalConjectures/ErdosProblems): Lean statements, annotations and formal proof references. Formalization alone is not a proof.
- [Solved Conjectures](https://github.com/1337isnot1337/solved-conjectures) and [OpenAI mathematics](https://github.com/openai/math): search their indexes and research branches for direct manuscripts and stated review scope.
- Search [arXiv](https://arxiv.org/), [DataCite](https://commons.datacite.org/), [Palomar](https://palomar-registry.org/), [GitHub](https://github.com/) and the research literature for additional proof, partial proof, correction and withdrawal leads. Search failures are unknown, not proof of absence. Respect robots and access restrictions; do not scrape erdosproblems.com.

## Add or refresh

When researching a problem, check its entry and live sources before selecting or claiming it. Add useful primary links to `resources.json`, keyed by problem number, with `title`, `url`, `kind`, `note`, and `date` (YYYY-MM-DD). State exact scope, conditions, review status and attribution in the note; keep conflicting or withdrawn evidence and identify it. Do not upgrade a status solely from an announcement, a tracker label, a Lean theorem name or an automated summary. Update the swarm's local problem notes as appropriate and follow the existing claim protocol.

For Ledger detail imports, save authorized API responses as `<number>.json` in a local directory, then run `python tools/import_ledger_evidence.py /path/to/details --date YYYY-MM-DD` before rebuilding. Only supplied problem records are replaced; other observations and manually curated resources are retained. A refreshed detail record can legitimately change or remove earlier source entries, so inspect the diff and preserve important withdrawn or conflicting history separately in `resources.json`. Importing a source's label is not independent verification.

To regenerate, obtain the public [community YAML](https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml), [Ledger API](https://erdosledger.com/api/problems), and complete [Plasma recursive tree](https://api.github.com/repos/plasma-ai/erdos/git/trees/main?recursive=1) into local files, and record the exact matching community and Plasma commit hashes. Install PyYAML in your environment, then run:

```sh
python tools/build_erdos_encyclopedia.py --community /path/problems.yaml --ledger /path/ledger.json --plasma /path/plasma-tree.json --date YYYY-MM-DD --community-rev COMMIT --plasma-rev COMMIT
```

Use content fetched at those exact revisions, not moving `main`, when assigning the hashes. Inspect differences and source coverage, retain `resources.json`, and never replace unavailable data with guesses. Refreshing is a snapshot, not a substitute for an individual current status and literature check. Generated data may be redistributed subject to the underlying sources' terms; verify permissions before copying substantive text.
