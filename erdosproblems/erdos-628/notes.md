# Notes on 628

## December 30, 2026

- File 115: degree 11 eliminated for claw-free \(k=9\), leaving the 12-regular case.
- SAT experiments (`work/628/scripts/` on the `compute/tier2` branch) show the current local constraints are satisfiable for the 12-regular case, so a new non-local idea or a stronger local lemma is needed.

## Dead ends recorded in the handoff

- Song's local lemma gives no gain for claw-free \(t=4s-2\).
- The published proof of the claw-free \((3,10)\) case has an unsupported last step.
- The equality clause in Rolek–Song Theorem 1.4 has an unjustified last case and is not formalized.

## Next targets

1. Claw-free double-critical \(k=9\), 12-regular.
2. Open Tihany cases \((2,5)\), \((3,6)\), \((4,4)\).
3. Claw-free \(K_s\subseteq G\) with \(t\ge4s-2\).
4. \(K_4\)-free: a \(C_7\)-clone case, then using \(R(4,4)\le18\).
5. General-\(k\) double-critical, \(\omega=k-2\) branch.
