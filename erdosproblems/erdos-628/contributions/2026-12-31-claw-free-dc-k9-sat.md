# Claw-free double-critical graphs with \(k=9\) do not exist (computer-assisted, 2026-12-31)

**Claim.** There is no claw-free, \(K_9\)-free, 9-chromatic double-critical graph without isolated vertices. Equivalently, the claw-free case of the double-critical graph conjecture holds for \(k=9\). Rolek and Song settled \(k\le8\).

**Status.** The reduction to 12-regular graphs is Lean-checked (`work/628/Erdos628_dc_k9_claw_free_12_regular.lean`, file #115). The 12-regular case is refuted by 21 SAT instances, each solved by CaDiCaL with a DRAT proof checked by drat-trim on GitHub Actions. Every constraint family in the SAT model is justified below, either by a Lean-checked lemma or by a short written argument. This is AI-assisted and computer-assisted work. It has **not** been checked by an independent human expert, and the SAT encoding itself is not formalised.

## Setting

\(G\) is claw-free, \(K_9\)-free and 12-regular, with \(\chi(G)=9\) and \(\chi(G-u-v)=7\) for every edge \(uv\). For an edge \(xy\), write \(W=N(x)\cap N(y)\), \(A=N(x)\setminus N[y]\) and \(B=N(y)\setminus N[x]\), with \(d=|A|=|B|\). Let \(\bar H_v\) be the non-adjacency graph on \(N(v)\), and call \(d=\deg_{\bar H_x}(y)\) the weight of \(xy\). The SAT model ([`work/628/scripts/sat_k9_reg12_2v.py`](../../../work/628/scripts/sat_k9_reg12_2v.py)) represents \(x,y,W,A,B\), all adjacencies among them, and a 7-colouring of \(G-x-y\) on \(W\cup A\cup B\).

## Constraint families and their justification

| Family | Justification |
| --- | --- |
| claw-free, degrees \(\le12\), \(K_9\)-free on the model | hypotheses (induced subgraph) |
| \(\lvert N(u)\cap N(v)\rvert\ge7\) for every edge (so \(d\le4\)) | Lean `common_nbrs_ge` (Kawarabayashi–Pedersen–Toft) |
| no \(\bar H\)-degree 1 | Lean `no_non_nbr_deg_one` (with the perfect matching below, every weight \(d\ge2\)) |
| \(\bar H_x,\bar H_y\) have perfect matchings | there is an edge \(zw\) with both ends outside \(N[x]\) (otherwise some \(z\notin N[x]\) has \(N(z)\subseteq N(x)\), contradicting vertex-criticality); a 7-colouring of \(G-z-w\) puts \(N(x)\) into 6 colour pairs. It is also what excludes weight \(d=0\), so the theorem does use it, although all 21 instances stay UNSAT without it (run `52887727638`) |
| \(A\), \(B\) cliques | \(x\), \(y\) and two non-adjacent vertices of \(A\) form a claw |
| every colour on \(W\); colour paths \(x-s-w-y\) | Lean `common_color_in_every_col`, `path_color_nat` |
| per-vertex structure: for \(y'\in N(x)\), \(N(x)-y'\) is 4 colour pairs + 3 singletons in a 7-colouring of \(G-x-y'\); singletons and one vertex of each pair are adjacent to \(y'\) | \(\alpha(N(x))\le2\) and the common-colour lemma |
| per-vertex "#bad \(\le h\)" | (hand argument from a Lean lemma) each bad vertex's colour has a neighbour of \(y'\) outside \(N[x]\) by Lean `cover_of_anticomplete` (Rolek–Song Lemma 2.4(a)); bad vertices have distinct colours, and \(y'\) has exactly \(h=\deg_{\bar H_x}(y')\) neighbours outside \(N[x]\) |
| per-vertex partner clause (\(h+d_p+d_a\le10\)) | (hand argument) the proof of Lean `partner_lemma`, using \(\lvert N(x)\cap N(y')\rvert=11-h\) exactly and the actual \(\bar H\)-degrees of \(p\), \(a\) in place of the bound 3 |
| class count (patterns Z, P2, P4) | exactly-2 rule (a vertex off \(N[x]\cup N[y]\) has exactly 2 neighbours in each other colour class); double counting gives \(14\lvert I_i\rvert=2(n-2)+d_i(x)+d_i(y)-\mathrm{Def}_i\); the excesses \(e_i=d_i(x)+d_i(y)-\mathrm{Def}_i\) are congruent mod 14 and sum to 0, with \(e_i\le4\); and \(e_i\ge-22\), because each model vertex \(v\) has total deficit \(\sum_i\mathrm{def}_i(v)=\lvert\{x,y\}\cap N(v)\rvert\), so \(\sum_i\mathrm{Def}_i=2\lvert W\rvert+\lvert A\rvert+\lvert B\rvert=22\). Residue 0 forces all \(e_i=0\) (Z); residue 2 allows only \(\{2,-12\}\) (P2); residue 4 only \(\{4,-10\}\) (P4; \(-24<-22\)); odd residues and residues \(\ge5\) admit no zero sum |
| Kempe parity, isolated-vertex swaps | each Kempe graph \(B_{ij}\) has max degree 2, so its deficit is twice its number of path components; recolouring an isolated vertex of \(B_{ij}\) is another 7-colouring, whose pattern must again be valid and still satisfy the common-colour lemma |
| colour symmetry breaking in Z | Z is colour-symmetric; \(A\) is a clique |
| `odd=L` / `bip,bipx=s` | case split below (`oddmin` is only used in a robustness check; `bipx=5,7` are vacuous because a bipartite \(\bar H_x\) with a perfect matching has sides 6+6, but harmless) |

## Case analysis (all UNSAT, DRAT-verified)

1. **Patterns.** P4 is UNSAT for \(d=2,3,4\); \(d=4\) is UNSAT in Z and P2; \(d=3\) is UNSAT in P2; P2 with all weights 2 is UNSAT. So the pattern is Z (it is global: \(n\equiv2\pmod 7\)) and every weight is 2 or 3.
2. **Non-quasi-line.** Some \(\bar H_x\) has an odd cycle. Take a shortest one (induced, length \(L\in\{5,7,9,11\}\)) and \(y\) on it; then it is \(y,a_1,w_1,\dots,w_{L-3},a_2\). In Z with weights \(\le3\), all 8 cases \((d,L)\) are UNSAT.
3. **Quasi-line.** Every \(\bar H_v\) is bipartite, so \(N(x)\) is two cliques of sizes \(s\) and \(12-s\) with \(s\in\{5,6,7\}\) (\(K_9\)-free). All 6 cases \((d,s)\) are UNSAT. This removes any dependence on the published quasi-line theorem.

| Instance | drat-trim | proof size | CNF sha256 prefix |
| --- | --- | --- | --- |
| `d=2,pat=P4` | VERIFIED | 22M | `1e77130565d6223c` |
| `d=3,pat=P4` | VERIFIED | 65M | `107d6ec06802435e` |
| `d=4,pat=P4` | VERIFIED | 13M | `ec84135db713f676` |
| `d=4,pat=Z` | VERIFIED | 61M | `b82bdd8c203625b4` |
| `d=4,pat=P2` | VERIFIED | 406M | `0fec95514c40aa6e` |
| `d=3,pat=P2` | VERIFIED | 1.8G | `8f9343435f25c961` |
| `d=2,pat=P2,cap=2` | VERIFIED | 127M | `9edf66d121fd98f5` |
| `d=2,pat=Z,cap=3,odd=5` | VERIFIED | 623M | `b6a6c2ffd66d6969` |
| `d=2,pat=Z,cap=3,odd=7` | VERIFIED | 63M | `51259da7012fd701` |
| `d=2,pat=Z,cap=3,odd=9` | VERIFIED | 16M | `05fd8cee027f8bac` |
| `d=2,pat=Z,cap=3,odd=11` | VERIFIED | 5.2M | `70bd6bdc1c858a01` |
| `d=3,pat=Z,cap=3,odd=5` | VERIFIED | 438M | `9fe32f371f9e5484` |
| `d=3,pat=Z,cap=3,odd=7` | VERIFIED | 75M | `d5447daa4614137e` |
| `d=3,pat=Z,cap=3,odd=9` | VERIFIED | 15M | `4cf7cdc006839776` |
| `d=3,pat=Z,cap=3,odd=11` | VERIFIED | 4.9M | `85625b27c11a250f` |
| `d=2,pat=Z,cap=3,bip,bipx=5` | VERIFIED | 4.9M | `945b665f76610ce4` |
| `d=2,pat=Z,cap=3,bip,bipx=6` | VERIFIED | 790M | `388cedf802e13705` |
| `d=2,pat=Z,cap=3,bip,bipx=7` | VERIFIED | 42M | `4b72bc869be67afa` |
| `d=3,pat=Z,cap=3,bip,bipx=5` | VERIFIED | 22M | `245014690530ec4b` |
| `d=3,pat=Z,cap=3,bip,bipx=6` | VERIFIED | 391M | `70122e6c86d2b347` |
| `d=3,pat=Z,cap=3,bip,bipx=7` | VERIFIED | 11M | `8c35d12801e69a1f` |

Certification runs: GitHub Actions `erdos628-cert.yml`, runs `52886563031` and `52887574586`. Reproduce with `gh workflow run erdos628-cert.yml --ref main -f script=sat_k9_reg12_2v.py -f drops='["<instance>"]'`; a hash difference means the script changed after these runs.

## Independent audit

A separate review pass (2026-12-31) traced every clause family in the script against these justifications, regenerated all 21 CNFs (hashes match after LF normalisation), checked the cardinality encoder against brute force, and fed a real claw-free 12-regular graph (\(C_n^6\)) through the counting/parity encoding (satisfiable, as it should be with double-criticality removed). It found no invalid family. Its two write-up gaps (the \(e_i\ge-22\) step and the role of the perfect matching for \(d=0\)) are fixed above. The Lean file was not recompiled in that pass; it is GREEN in CI (#115).

## Robustness checks

- Without the perfect-matching family, all 21 instances stay UNSAT (run `52887727638`).
- Without the "#bad" family, everything except the two \(L=5\) instances stays UNSAT (run `52888558182`).
- With \(x\) chosen to minimise odd girth, \(L\ge7\) is UNSAT even without any class count (run `52884505427`).

## What would make this a theorem in the formal sense

Formalising the SAT encoding (or reproving the cases by hand), formalising the class-count lemmas, and independent review of the encoding. The natural next target is a human proof of the \(L\ge7\) cases, which need only local lemmas.
