# Exact half-turn prescription with small projection deficit

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted,
unreviewed. Use the notation and hypotheses of [exact deck](exact-deck.md)
and the projected maximum of [deck flow loss](deck-flow-loss.md).

For $\beta>1/3$ the same prescription $\lambda=\beta$ works if
$$
 \Delta=\beta^2-(V_N-V_D)\le\beta(1-2\beta).
$$
Equivalently it suffices that $V_N-V_D\ge\beta(3\beta-1)$.
The quotient uses all projected labels.

Indeed let $e$ count split equal pairs divided by $N$ in a residual
closed cut $A$. Put $M=2H(A)-2\beta(q-r)$. The original repair gives
$$
 M\ge q(1-2\beta-q)+2r(\beta-q-r).
$$
So only $1-2\beta<q\le\beta$ needs work. Each of the two repairs
leaves precisely the entering mixed pairs and the split equal pairs
split. Lowering either repaired set by one therefore produces an
admissible function with mixed count divided by $N$ equal to
$\beta-q+e$. Sorting bounds its variance by $V_D+(\beta-q+e)^2$.
Average the two resulting inequalities, using the repaired densities
$p\pm r$ and the identity for the sum of their centered demands.
This gives
$$
 M+\Delta\ge p(1-p)-r^2-r-2\beta(q-r)+\beta^2-(\beta-q+e)^2.
$$
Since $q+r+e\le\min(p,1-p)$ the right side is at least
$$
 q(1-2q)+2r(\beta-q-r)+e(1-2\beta-2e-2r).
$$
Here $2e\le1-2\beta$ and $r\le\beta-q$. Dropping nonnegative
terms and bounding $-2er$ from below gives
$$
 M+\Delta\ge q(1-2q)-(1-2\beta)(\beta-q)
 =\beta(1-2\beta)+2(q-1+2\beta)(\beta-q).
$$
This proves all required cuts under the stated hypothesis.

[Integer check](check_repaired.py) passed 20,820 cuts on 377
normalized maximizing lists for all generating label sets containing
zero and the half-turn at order eight and smooth orders four and
sixteen. Of 157 lists above one third, 56 meet the new condition.
All passed the exact prescription directly. The condition is only
sufficient. The next obstruction is the case of large deficit,
especially fully mixed pairs where the bound requires zero deficit.
Other valuations remain unconstrained.
