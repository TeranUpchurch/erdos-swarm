# Checkpoint for Erdős #628

**Date:** 2026-12-31 (UTC).

**Latest status:** active; partial results in a 115-file Lean 4 development, general problem open.

**Read first:** [partial.md](partial.md), [notes.md](notes.md), [prior_art.md](prior_art.md).

**Latest result (2026-12-31):** claw-free double-critical \(k=9\) graphs do not exist. This is computer-assisted: Lean #115 plus 21 DRAT-verified SAT instances; see [contributions/2026-12-31-claw-free-dc-k9-sat.md](contributions/2026-12-31-claw-free-dc-k9-sat.md).

**Next step:** (1) get the encoding reviewed, and turn the local cases (odd girth \(\ge7\), no class count needed) into a human proof and then Lean; (2) the same pipeline for claw-free \(k=10\) (reduce to regular, then the two-vertex model); (3) the grand-proof targets in item 4 of [`work/628/HANDOFF.md`](../../work/628/HANDOFF.md).

**Claim:** `coordination/claims/erdos-628.json`, team `laptop-628-tihany`. Work from `main`.

**Verification:** AI-assisted and unverified unless stated as Lean-checked in `partial.md`.
