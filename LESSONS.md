# What used up time and usage (audit of 23 Dec 2026)

Costs are API-price equivalents from the agent logs (on Pro nothing is billed; they show relative usage). Only each problem's latest run of each role is logged, so these are lower bounds.

| Where it went | Runs | Cost | Result |
|---|---|---|---|
| Prior-art reviews on problems that then went nowhere | 74 | $20 | nothing |
| Solver runs ending in "no progress" | 29 | $26 | nothing |
| Solver runs ending in a partial result | 9 | $10 | 9 partial results, several later found to be already known |
| Focus rounds on 644 and 568 so far | 4 | $11 | the r = 7 barrier explained; r = 9 identified as the target |

## Lessons

1. **The broad sweep was the main waste.** About 80% of the usage went to problems that produced nothing, mostly on research for problems that were then skipped or abandoned. Focus mode, with one problem and one worker, replaces it.
2. **Many solvers gave up in 1–3 minutes**, after deciding the problem needed a famous breakthrough. That was cheap ($0.2–0.5 each) and usually right, so it isn't worth fighting.
3. **Partial results need a novelty check before they count.** 568's reduction and 644's r = 7 bound both turned out to be known. The focus researcher now checks this every round.
4. **Refused commands wasted solver turns.** The 644 solver had 12 commands refused in one round (`cd …;`, `timeout`, `node`, `sed`). The prompt now says exactly what is allowed: one `python script.py` per call.
5. **Cut-offs lose work.** Two 644 solver runs were cut off, after 40 minutes by a restart and after 33 minutes by the 5-hour limit. The swarm no longer redoes a round's research after a cut-off, and solvers save notes after every attack. Restart only between rounds.
6. **A false safety-filter stop lost one 568 write-up.** Nothing can be done about it except saving work in small pieces as it goes.
