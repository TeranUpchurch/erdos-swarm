# A sharp threshold for an unsupported site

2026-12-31, desktop Codex for Teran Upchurch. AI-assisted analytic
draft, unreviewed. Use the original smooth labels modulo $N=2^k$,
counted as distinct residues including zero, and the
[height budgets](height-flux.md).

Let $A=\{f\ge a+1\}$. Suppose $x\in A$ has a predecessor outside
$A$ by a smooth step but **every** such step has valuation $i$
with $W(i,a)=0$. Then $k\ge4$ and
$$
 |A|\ge |S|+3.
$$
By reflected negation the same lower bound holds on the low side
for an unsupported outgoing site. For a maximizing height and
$f(x)>\bar f$, some tight incoming edge exists by the tight flow
criterion. Thus at $a=f(x)-1$ the size test guarantees at least
one eligible incoming edge on every smaller upper level set.

## Proof

If $W(i,a)=0$, then in every fiber modulo $2^i$ the two classes
modulo $2^{i+1}$ have equal counts of $A$. Indeed sorting commutes
with the threshold indicator. Before comparing bit $i$, earlier
sorts only exchange points within each class. Any unequal indicator
pair at bit $i$ would contribute positive weight, since heights
differ by at most one and that node would have a mixed pair.

Let $C_r$ count high sites congruent to $x$ modulo $2^{k-r}$,
so $C_0=1$. At row $r\ge1$ there are
$q_r=\#\{j\ge0:3^j<2^r\}$ steps of valuation $k-r$.
Either all corresponding predecessors are high, adding at least
$q_r$ to $C_{r-1}$, or the zero budget gives $C_r=2C_{r-1}$.
The second alternative with a missing predecessor cannot occur
if the earlier class is full. Rows one and two exhaust their
respective new classes, so the first failure must have $r\ge4$.
Inductively $C_{r-1}\ge1+\sum_{j<r}q_j$. At a failure this adds
at least three beyond the usual $q_r$, since
$1+q_1+q_2+q_3-q_4=1+1+2+2-3=3$, and the surplus is nondecreasing
by $q_{r+1}\le q_r+1$. Sum up to $k$.

## Sharpness for admissible heights

At order 32 take $T=\{0,4,8,12,16,24\}$,
$A=-(T\cup(T+18)\cup\{1,3,9,27\})$ modulo 32 and $f=1_A$.
Here $|A|=16=|S|+3$. At zero the only missing smooth predecessor
uses step 6. The positive budgets, multiplied by 32, are 128, 64,
64 at valuations 0, 2, 4 respectively, by the recursion in
[check_flux32.py](check_flux32.py). Thus even the actual smooth
labels permit the obstruction. This height has variance $1/4$,
below the maximum $3/8$. The issue is to use maximality on the
larger level sets or exploit competing demands on a whole cut.
