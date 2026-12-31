# Problem 810: partial results

The formal statement asks for \(\varepsilon>0\) such that for all large \(n\) there is a graph on \(n\) vertices with at least \(\varepsilon n^2\) edges and an \(n\)-colouring in which every 4-cycle is rainbow. Nothing below decides it.

## Circulant reduction (derived; unreviewed)

Take the Cayley graph on \(\mathbb Z_n\) with symmetric connection set \(S\), colouring \(\{x,x+s\}\) by \(x+h(s)\) where \(h(-s)=h(s)-s\).

- A bad 4-cycle exists iff \(h\) is not injective, or there are \(s\ne\pm s'\) in \(S\) with \(h(s)-h(s')\in S\) and \(k(s)-k(s')\in S\), where \(k(s)=h(-s)\).
- Equivalently, with \(A=h(S)\), there is a fixed-point-free involution \(\tau\) of \(A\) with distinct differences forming \(S\) that sends edges of the Cayley graph on \(A\) to non-edges apart from matched pairs.
- A linear \(h\) (the sum colouring) requires \(S\) to be free of 3-term progressions, so Roth's theorem rules it out. For linear \(\tau\), Szemerédi/Roth gives a negative answer within the circulant class; general \(\tau\) would need a new Roth-type theorem.

## Computation

- Annealing over circulants, best \(e/n^2\): 0.226 (\(n=31\)), 0.220 (41), 0.216 (51), 0.197 (61), 0.185 (81), 0.159 (151), 0.149 (201). The values \((e/n^2)\ln n\) stay near 0.8. This is heuristic evidence only.
- Multiplicative family over \(\mathbb F_p\) with \(S=\pm H\), \(H\) of index 6 (\(p\equiv7\bmod 12\)): density \(1/6\) for many parameters up to \(p=631\), but none at \(p=439,727,859,1039\). A Weil-bound argument indicates every fixed-index piecewise-linear family of this kind fails for large \(p\).
- Two families on \(\mathbb F_p^2\) and \(\mathbb F_{p^2}\) do worse than circulants and degrade as \(p\) grows.

Programs: [circ.c](scripts/circ.c), [mult.c](scripts/mult.c), [scan.c](scripts/scan.c), [fq2.c](scripts/fq2.c), [fieldfam.py](scripts/fieldfam.py).
