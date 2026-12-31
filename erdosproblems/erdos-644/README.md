# Erdős Problem #644 — local 2-point transversals of k-uniform families

**Status:** partial research; both questions remain open in these notes. The main result is **f(k,9) ≤ 0.6925k + O(1)** (Theorem L5); the conjectured value is 2/3. L5 was checked between rounds by the main Claude thread, by hand, with the round's verifiers and with an independent random audit of 18,881 states. It has not been peer reviewed. When it was proved (24 Dec 2026), the best bound posted elsewhere was 0.7174k (Javilop).

- [Partial results and proof drafts](partial.md): Theorems A to L5, plus Theorem B+ (round 13, not refereed)
- [Progress, dead ends and next steps](notes.md)
- [Prior-art checks and references](prior_art.md)
- [Research rounds](research.md): 13 rounds of literature and strategy notes, including the 12b review of what r = 9 can and cannot answer
- Referee reports: [L5](REFEREE_L5.md), [round 10](REFEREE_r10.md), [round 9](REFEREE_r9.md), [round 8](REFEREE_r8.md)
- [Digest of the erdosproblemaday.com submissions](epad_submissions.md) and [of the two papers read](papers.md) (Fon-Der-Flaass–Kostochka–Woodall 1999, Kostochka 2002; the PDFs are not included)
- [Statement, verifiers (verify10–12.py, sample11.py) and certificates](../../work/644/)

**Resume:** the method stalls near 0.69 on the rigid line q = r = d(p), p ∈ [0.445, 0.47], of piece B. Three ideas have not been tried (research.md, round 12b): test whether that barrier is a real construction (an exact MILP), a counterexample search at r = 7, and running the same light-triple method at r = 12.

Worked on by the Claude Code swarm on the desktop, 23–24 Dec 2026: 13 solver rounds, with refereeing and research sweeps by the main thread. These are AI-assisted drafts; claims require independent verification.
