# Counterexamples to general half-turn prescriptions

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted,
unreviewed. Neither example uses precisely the smooth family.
They disprove extending [exact deck](exact-deck.md) to all mixed
fractions with just the binary steps. Even the **total** top
budget from [height flux](height-flux.md) is impossible.

## A nonbinary obstruction

At order 16 take labels $0,1,2,4,5,6,8,12$ and heights in residue
order given by the digits of 0112111212221223. The score
$16^2\operatorname{Var} f$ is 128, maximal by two enumerations
below. Put $A=\{4,8,9,10,12,13,14,15\}$. All nonvertical tight
successors from $A$ remain in $A$. Every one of the six vertical
rises enters it, with low endpoints $0,1,2,5,6,7$. Summing
divergence over $A$ bounds total vertical weight by
$\sum_A(f-3/2)=2$, below the prescription $36/16$.
The independent Python enumeration with
[maximum search](check_tight_flow.py) reproduced score 128 and
[lexicographic transport](check_flat_support.py) attained 2.

## Doubling closure alone also fails

Let $N=2D\ge16$ and take all residues except $D-1,N-1$.
This includes the smooth labels when $D$ is divisible by eight,
and is closed under doubling. Every residue is reached in two
steps by the size of the family. For span two the minimum and
maximum sets have at most two points each by the missing steps,
so the variance about the middle is at most $4/N\le1/4$.
Thus any balanced binary height maximizes variance.

Give both lifts of zero height zero and both lifts of $D-1$
height one. For the other pairs give the lower index height zero
and its partner height one. The two zero lifts together must send
one unit of flow, all into the $D-2$ mixed high sites, since the
two high lifts of $D-1$ are forbidden destinations. Their remaining
demand is at most $(D-2)/2-1$, below $(D-2)^2/N$ by $4/N$.
Thus even adding labels to the smooth family need not preserve
the proposed flow theorem. Binary maximizers are excluded for
the original family from order 32 by [sparse equal pairs](sparse-equal.md).

## Exhaustive check

[Checker](check_half16.cpp) enumerates all 2,048 order-16 families
containing zero and the binary steps. Translate a minimum to zero
and subtract it. A site's height is at most the number of ones in
its index by a binary path. Recursion checks all binary steps at
the later endpoint, recording every other permitted shift in a mask.
Maximizing over supersets gives each family's exact optimum.
A second pass tests every maximizing list for every compatible
family when $3b>16$, with $b$ the mixed count. The remaining cases
are covered by exact deck. Subtract the prescribed weights and use
integer augmenting paths on the remaining tight edges, in units
of $1/16$. Failure returns a residual cut of negative demand.

The local run counted 57,082 normalized binary-step admissible
lists. Of 449,721 family/list tests 10,248 failed in 48 families,
24 of them doubling closed. Of 4,281 tests with span above one,
eight failed. No failure occurred for the exact smooth family.
The enumeration concerns uniform vertical weights. Only the two
explicit arguments above are used here to rule out total budgets.
