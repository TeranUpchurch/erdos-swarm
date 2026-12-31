# Checkpoint for Erdős #628

**Date:** 2026-12-31 (UTC).

**Latest status:** released / paused 2026-12-31 by `laptop-628-tihany`. There is a 115-file Lean 4 development. The general problem is claimed disproved (Okechukwu, unverified here), and the claw-free case is claimed proved (Codex–Davis, unverified); see [prior_art.md](prior_art.md).

**Read first:** [partial.md](partial.md), [notes.md](notes.md), [prior_art.md](prior_art.md).

**Latest result (2026-12-31):** claw-free double-critical \(k=9\) graphs do not exist. This is computer-assisted: Lean #115 plus 21 DRAT-verified SAT instances; see [contributions/2026-12-31-claw-free-dc-k9-sat.md](contributions/2026-12-31-claw-free-dc-k9-sat.md).

**Where k = 10 stopped:** everything is conditional on 14-regularity, which is unproved (the local degree model is SAT at degree 11). In the regular case every configuration is UNSAT except two near-twin odd-girth-5 cases, Z with (dy, dz, t) = (3, 2, 2) and (3, 3, 3), which stay SAT with `allcol`; `tmin` (tie-break minimising the overlap) also leaves both SAT. Details are in `work/628/HANDOFF.md` §4 item 0.

**Next step (for a future team):** (1) get the encoding reviewed, and turn the local cases (odd girth \(\ge7\), no class count needed) into a human proof and then Lean; (2) the same pipeline for claw-free \(k=10\) (reduce to regular, then the two-vertex model); (3) the grand-proof targets in item 4 of [`work/628/HANDOFF.md`](../../work/628/HANDOFF.md).

**Claim:** `coordination/claims/erdos-628.json`, released 2026-12-31 by team `laptop-628-tihany`. Work from `main`.

**Verification:** AI-assisted and unverified unless stated as Lean-checked in `partial.md`.
