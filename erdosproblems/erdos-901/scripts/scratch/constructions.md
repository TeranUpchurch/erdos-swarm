# Explicit constructions for Erdos #901 / Property B, seeding m(5) search (compiled 2026-12-28)

"Verified" = checked by work/v.py (exhaustive backtracking over all 2-colourings, plus edge count, distinctness, sizes).

## State of the art (read first)
- 32 <= m(5) <= 51. Upper: Abbott-Hanson 1969. Lower 32: Grill-Linzmayer arXiv 2403.05674 (https://arxiv.org/pdf/2403.05674).
  An unrefereed claim of 33: github.com/AyushAg1002/property-b-m5-lower33 (Zenodo 10.5281/zenodo.22070117), seen only as a citation; not checked.
- S. Iordanis, "Certified Partial Results for Property B at Uniformity 5", Dec 2026, preprint, NOT peer reviewed, AI-assisted:
  https://zenodo.org/records/24813592 (pdf + 23 MB zip of code/data; zip not downloaded). Claims:
  * m_11(5)=m_12(5)=66 (S(4,5,11) optimal). Hence any <=50-edge obstruction has v>=13.
  * No obstruction with <=50 edges (any vertex set) contains >=44 of AHT's 51 edges. So "delete up to 7 AHT edges and add 6" is dead.
  * 1470 cycle types: all with 13<=v<=25 and C(v,5)/lcm(type)<=300. None gives an invariant obstruction with <=50 edges;
    every type reaching 51 gives AHT. DO NOT re-run these; any group containing such an element is excluded too.
  * Remaining lower bounds by v from double counting: v=13,14: 48; 15,16: 39; 17,18: 34; 19,20: 31; 21,22: 29; 23,24: 27; 25: 26.
    Up to v=16, a padded S(4,5,11) gives 66; three non-isomorphic 66-edge obstructions seen (also AHT with K_5^(3) core, v=15).
  * Aut(AHT) has a subgroup PSL(2,7) x W(D5), order 322560.
- WLOG every pair of vertices is covered (else merge them), so 50 edges*10 pairs >= C(v,2) => v <= 32.

## Lower bound m_v(5) formula
m_v(5) >= ceil( C(v,a) / (C(v-5,a-5)+C(v-5,b-5)) ), a=floor(v/2), b=v-a. m_9=m_10=126.

## 1. Seymour 1974 / Toft, n=4, v=11, 23 edges (VERIFIED non-2-colourable)
Source: list in Cherkashin, arXiv 2303.03803 (https://arxiv.org/pdf/2303.03803), Seymour J. LMS 8 (1974) 681-682. Edge list at bottom.
Structure: it is the AHT recipe with core = triangle on {8,9,10}, pairs (0,1),(2,3),(4,5),(6,7) (12 edges e+pair) plus 11 edges on the 8 pair vertices.
m(4)=23 (Ostergard 2014); he reports a unique example on <=11 vertices.

## 2. Abbott-Hanson-Toft recipe (arXiv 1602.00218 s.2.2, https://arxiv.org/pdf/1602.00218)
Core C: non-2-colourable (n-2)-graph. New A={a_1..a_n}, B={b_1..b_n}. A_K={a_i:i in K}, A'_K=A minus A_K; same for B. Edges:
 (i) e+{a_j,b_j} for e in C, all j;
 (ii) A_K + B'_K for |K| odd, 1<=|K|<=floor(n/2);
 (iii) A'_K + B_K for |K| even, 2<=|K|<=floor(n/2);
 (iv) A.
(The text extraction loses overbars; the placement in (ii)/(iii) is reconstructed and verified for n=5.)
Count n*|C| + 2^(n-1) (+ C(n,n/2)/2 if n even). n=5, C=Fano: 35+16=51, v=17 (VERIFIED). Edge list at bottom:
core vertices 0..6 (lines {i,i+1,i+3} mod 7), a_j=7+j, b_j=12+j. n=4 gives 23.

## 3. S(4,5,11), v=11, 66 edges (VERIFIED)
Derived from hexads of the extended ternary Golay code (S(5,6,12)) through point 11. Edge list at bottom. S(5,6,12) itself has 132 blocks (6-uniform).

## 4. Other general constructions, evaluated at n=5
- Multi-core (1602.00218 s.4): core (n-k)-graph, floor(n/k) k-graphs, floor(k/x) x-graphs (x = n mod k). k=2 or 3 gives 67; other k much worse.
- Generalised AHT (s.3), parameter k: A,B of size n+k-1, core (n-2k)-uniform; edges e+A_I+B_I (|I|=k) and, for each |I|=k-1, a copy of the
  AHT pair gadget outside I. n=5,k=2 gives 15+6*16=111.
- Mathews-Panda-Shannigrahi (DAM 180 (2015), recipe in 1602.00218 s.2.3): (n+1)2^(n-2)+(n-1)m(n-2) = 76; second variant (n+4)2^(n-3)+(n-2)m(n-2) = 57.
- Block construction (s.5) targets 3k+1 and similar; arXiv 1308.5766 improves only n=8 etc. (1269 = 2 m5 m3 + 8 m3^2 + gadget).
- Abbott-Moser m(ab)<=m(a)m(b)^a: n=5 is prime, useless. Gebauer (JCTA 2013): asymptotic only.
- Designs: de Vries: m(n,2n+1) meets the bound C(2n+1,n)/(n+2) iff an (n-1,n,2n+1) Steiner system exists; S(4,5,11) does (66).
  PG(2,4) has 21 lines of size 5 but is 2-colourable (projective planes of order >2 have blocking sets; not re-verified here).

## 5. Non-uniform hypergraphs (2303.03803)
q(H)=sum 2^-|e|. Explicit example: 16 vertices; the 20 lines of AG(2,4) (4-edges) + 60 8-edges; q=95/64 > 23/16.
8-edges: AG(2,4) has 120 proper 2-colourings, all 8+8; take one colour class from each complementary pair (their blue sets form a 3-(16,8,12) design).
(The paper's Figure 1 is a picture; generate AG(2,4) algebraically: points GF(4)^2.) Theorem 1.1 is a random construction (asymptotic only).
No small mixed 3/4/5-uniform examples and no uniform-from-mixed recurrence are given there.

## 6. Own computations on the AHT template (work/v.py; my results, not from literature)
- Template "7-edge core x 5 pairs + gadget D on A u B": colourings with no monochromatic-core-colour pair include 32 transversal ones,
  each needing a transversal edge equal to R or its complement, so |D|>=16. Exhaustive over all 2^16 choices of one of each complementary
  pair: exactly 2 work (one orbit under pair permutations/swaps). So this template is optimal at 51.
  With p=4 pairs a 5-uniform D is impossible (the 4+4 colourings cannot be blocked); p=6 costs >=42+16=58.
- Replacing the common Fano core by independently random Fano planes (of the 30 on 7 points) per pair: 0/200 random choices non-2-colourable.

## 7. Suggested search directions (heuristic)
1. Invariance under elements of small order (C(v,5)/lcm > 300: involutions, order 3, 4, ...), v=13..22, or non-cyclic groups with all elements such.
2. Local search / CEGAR from non-AHT starts: S(4,5,11) (66) plus extra vertices and edge deletions/splits; 66-edge variants on 15-16 vertices.
3. Mixed-size cores: find a small non-2-colourable H0 with edges of sizes 3,4,5, then extend each small edge by a gadget. Cost
   sum_e (extension cost) + gadget; to beat 51 with one common pair gadget (16 edges, 5 pairs) need core 3-part < 7 edges-equivalents,
   so the pair-extension must be applied non-uniformly (different pairs for different core edges, core edges of size 4 with single vertices).
4. Asymmetric AHT: allow core-type edges e+{a_i,b_k} or e on a larger core (8-10 vertices) together with a re-optimised D; must differ from AHT in >=8 edges.

## Edge lists

```
# Seymour-Toft 4-uniform, v=11: 23 edges, 0-based
{0,1,8,9} {2,3,8,9} {4,5,8,9} {6,7,8,9} {0,1,8,10} {2,3,8,10} {4,5,8,10} {6,7,8,10} {0,1,9,10} {2,3,9,10} {4,5,9,10} {6,7,9,10} {0,2,4,7} {0,2,5,6} {0,3,4,6} {0,3,5,6} {0,3,5,7} {1,2,4,6} {1,2,5,6} {1,2,5,7} {1,3,4,6} {1,3,4,7} {1,3,5,7}
```

```
# Abbott-Hanson 5-uniform AHT, v=17: 51 edges, 0-based
{0,1,3,7,12} {1,2,4,7,12} {2,3,5,7,12} {3,4,6,7,12} {0,4,5,7,12} {1,5,6,7,12} {0,2,6,7,12} {0,1,3,8,13} {1,2,4,8,13} {2,3,5,8,13} {3,4,6,8,13} {0,4,5,8,13} {1,5,6,8,13} {0,2,6,8,13} {0,1,3,9,14} {1,2,4,9,14} {2,3,5,9,14} {3,4,6,9,14} {0,4,5,9,14} {1,5,6,9,14} {0,2,6,9,14} {0,1,3,10,15} {1,2,4,10,15} {2,3,5,10,15} {3,4,6,10,15} {0,4,5,10,15} {1,5,6,10,15} {0,2,6,10,15} {0,1,3,11,16} {1,2,4,11,16} {2,3,5,11,16} {3,4,6,11,16} {0,4,5,11,16} {1,5,6,11,16} {0,2,6,11,16} {7,13,14,15,16} {8,12,14,15,16} {9,12,13,15,16} {10,12,13,14,16} {11,12,13,14,15} {9,10,11,12,13} {8,10,11,12,14} {8,9,11,12,15} {8,9,10,12,16} {7,10,11,13,14} {7,9,11,13,15} {7,9,10,13,16} {7,8,11,14,15} {7,8,10,14,16} {7,8,9,15,16} {7,8,9,10,11}
```

```
# S(4,5,11), v=11: 66 edges, 0-based
{0,1,2,3,4} {0,1,2,5,8} {0,1,2,6,9} {0,1,2,7,10} {0,1,3,5,7} {0,1,3,6,10} {0,1,3,8,9} {0,1,4,5,6} {0,1,4,7,9} {0,1,4,8,10} {0,1,5,9,10} {0,1,6,7,8} {0,2,3,5,6} {0,2,3,7,8} {0,2,3,9,10} {0,2,4,5,10} {0,2,4,6,7} {0,2,4,8,9} {0,2,5,7,9} {0,2,6,8,10} {0,3,4,5,9} {0,3,4,6,8} {0,3,4,7,10} {0,3,5,8,10} {0,3,6,7,9} {0,4,5,7,8} {0,4,6,9,10} {0,5,6,7,10} {0,5,6,8,9} {0,7,8,9,10} {1,2,3,5,9} {1,2,3,6,7} {1,2,3,8,10} {1,2,4,5,7} {1,2,4,6,8} {1,2,4,9,10} {1,2,5,6,10} {1,2,7,8,9} {1,3,4,5,10} {1,3,4,6,9} {1,3,4,7,8} {1,3,5,6,8} {1,3,7,9,10} {1,4,5,8,9} {1,4,6,7,10} {1,5,6,7,9} {1,5,7,8,10} {1,6,8,9,10} {2,3,4,5,8} {2,3,4,6,10} {2,3,4,7,9} {2,3,5,7,10} {2,3,6,8,9} {2,4,5,6,9} {2,4,7,8,10} {2,5,6,7,8} {2,5,8,9,10} {2,6,7,9,10} {3,4,5,6,7} {3,4,8,9,10} {3,5,6,9,10} {3,5,7,8,9} {3,6,7,8,10} {4,5,6,8,10} {4,5,7,9,10} {4,6,7,8,9}
```
