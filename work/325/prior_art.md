# Prior art for Erdős Problem 325

## verdict
unsure

## evidence
- Proved for large k: Browning–Heath-Brown (Invent. Math. 157, 2004, 'Equal sums of three powers') show f_{k,3}(x) ~ (c/6)x^{3/k}, c=Γ(1+1/k)^3/Γ(1+3/k), for k>=33. They count non-trivial solutions of x1^d+x2^d+x3^d=x4^d+x5^d+x6^d with max<=B, using Salberger's bound for rational points off the planes. Sum r(n)^2 ~ 6c x^{3/d}, then Cauchy–Schwarz.
- Ledger and the Erdős Problem a Day report (2026-07) say Salberger (Ann. Sci. ENS 2005, Cor. 4.6 / Rem. 4.7) extends the asymptotic to k>=26. For k=23,24,25 Cauchy–Schwarz with Salberger's explicit bound gives only exponents (6-ρ_k)/k, about 0.1288, 0.1241, 0.1197, below 3/k. I could not read the Numdam PDF text (it fetched as binary), so I did not verify Cor. 4.6 myself. A 2019 announcement of d>=11 and a private-communication claim of k>=16 are unverified.
- k=3: best unconditional bound is Wooley, 'Sums of three cubes, II' (Acta Arith. 2015, arXiv 1502.01944), f_{3,3}(x) >> x^{0.91709477}. Earlier: Davenport 13/15, Wooley ξ=0.2496 giving 1-ξ/3. Exponent 1 is still open.
- For 4<=k<=22 the best verified general bound is Vaughan (Acta Math. 162, 1989, 'A new iterative method in Waring's problem'), around x^{3/k-1/k^2} (the exact form is from the Problem a Day report; I did not see the theorem). The weaker form x^{3/k-ε} is open in 3<=k<=25 as far as I can verify.
- formal-conjectures 325.lean: main statement and the 'weaker' x^{3/k-ε} variant are both tagged research open; only the k=3 Wooley variant is marked solved. The erdosproblems status as of 2026-01-14 is open, and I found no 2026 source that resolves it.
- Unreviewed full-range claim: github skyvegetable666/waring-paucity-lean says it proves the strong form for k>=4 and the weak form for k=3 (so the k=3 exponent-1 case stays open). The method is Fujita-invariant gaps on smooth hypersurfaces plus Vojta/Bombieri–Lang-type input. The author's own page says the 292k-line Lean proof was not fully compiled, and the repo has 0 stars and no external review. It is probably conditional or unsound, but it is a public claim.
- vibemathing repo for #325 is only a harness scaffold with no mathematics. The lefttosolve2/open-math-agents PRs are AI-agent Lean reductions, and the status leads show no new theorem in them.

## not checked
- Full text of Salberger 2005 Cor. 4.6 / Rem. 4.7 and of the Browning–Heath-Brown paper (PDFs came back as binary).
- The paper.pdf in the skyvegetable666 repo (to see whether its input is conditional on Vojta or Bombieri–Lang).
- Vaughan's Theorem 1.4 exact exponent, and Salberger's 2023 PLMS paper 'Counting rational points on projective varieties'. Neither was read, and the 2023 paper may improve the k thresholds.

## known results
- k>=33: asymptotic (c/6)x^{3/k}, Browning–Heath-Brown 2004. The input is the o(B^3) count of non-permutation solutions of the six-variable equal-sum equation.
- k>=26: same asymptotic via Salberger 2005 (reported by the Ledger and Problem a Day; I did not verify it in the paper).
- k=23,24,25: only exponents of about 0.1288, 0.1241, 0.1197 (Problem a Day), because Salberger's energy exponent is still above 3 (about 3.037, 3.022, 3.0084).
- k=3: x^{0.917} (Wooley 2015), using smooth-Weyl-sum moment estimates for 4<=s<=8 within an efficient-congruencing/iterative framework.
- Related: Mahler–Erdős for sums of two k-th powers; Heath-Brown's 'Sums and differences of three k-th powers' (arXiv 0806.4330) uses Salberger's method for rational points near the curve x1^k±x2^k±x3^k=0. Marmon handles four k-th powers.
- Computation (Problem a Day): the 1,373,701 triple sums with bases up to 200 are distinct for 7<=k<=32. This is finite evidence only.

## failed approaches
- Cauchy–Schwarz on the energy E(B)=#{a^k+b^k+c^k=d^k+e^k+f^k}: f >= (B^3)^2/E gives B^{3/k..} only if E<<B^{3+ε}. Salberger's non-permutation bound stays above B^3 for k<=25, so the argument stalls at k=25.
- Vaughan/Wooley circle-method and iterative methods for 4<=k<=22 lose a power of k in the exponent (3/k-1/k^2 versus 3/k-ε). For cubes, the six-variable energy cannot be shown to be B^{3+ε} because it contains cubic-surface-like families, so only the 0.917 exponent results.
- AI-agent PRs on lefttosolve2/open-math-agents and the vibemathing scaffold produced reductions and Lean stubs only. Nothing in the status leads shows a new bound or a counterexample.

## tractability
2

## attack
The problem is partly solved: k>=26 (maybe lower) is done by the Browning–Heath-Brown/Salberger method, and the fully open range is 3<=k<=25. Reduction: it is enough to show #{(a,b,c,d,e,f) in [1,B]^6 : a^k+b^k+c^k=d^k+e^k+f^k} << B^{3+ε}. Then Cauchy–Schwarz gives f_{k,3}(x) >> x^{3/k-ε}. Line 1 (rational points): redo Salberger's Cor. 4.6 with the newest uniform bounds on points of bounded height off linear subspaces (Salberger 2023 PLMS, Heath-Brown/Bombieri–Pila determinant method, Walsh and Castryck–Cluckers–Dittmann–Nguyen). Check the numerics for k=16..25, where the energy exponent is just above 3, then for k=11..15 against the 2019 claim. Obstacle: the exponent is just above 3, so the improvement must be small and uniform in the Zariski-closed bad sets (planes and curves). Line 2 (hybrid): split solutions by size of the common sum n. Use the circle method with Vaughan/Wooley mean values (Weyl sums over smooth numbers) for the generic range, and Salberger's point counting for the rest. Obstacle: both give exponents above 3 in the middle range of k. Line 3 (counterexample search): for k=3, directly search the energy for a family of the form a^3+b^3+c^3=d^3+e^3+f^3 with many solutions (parametric solutions, Ramanujan/Euler-type, or elliptic-fibration families). If their count is B^{3+δ}, then Cauchy–Schwarz cannot work, and a new idea is needed for k=3. Unconventional idea: treat the problem as sumset or additive-energy growth for the set of kth powers. Use a deletion or sparse-regularity argument to show that either the set {a^k+b^k+c^k} has size B^{3-ε}, or the 6-variable solutions concentrate on a few low-degree hypersurfaces that can be handled by the determinant method. Do not rely on skyvegetable666's Vojta-based claim without reading its input assumptions."
