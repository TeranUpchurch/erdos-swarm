# Notes on Erdős 531 (attempt 1, 2026-12-23)

- The claim is open-ended ("estimate F(k)"). Best known: 2^(2^(k-1)/k) <= F(k) <= tower of bounded height
  (tw_3(200k^2) per an unreviewed Lean repository). Settling it would mean closing the gap of one exponential.
- In this session I made no new mathematical progress. The realistic target is still an upper bound of
  2^(2^(k^C)). The obstacle: building nested Sanders-style density-increment structures for k generators
  loses one extra exponential.
- Advice for the next attempt: do not use small-case computation (F(2)=9, F(3)=54 are known, and these values
  say nothing about asymptotics). Do not try random-colouring refinements of the lower bound either: they change
  only second-order terms.
