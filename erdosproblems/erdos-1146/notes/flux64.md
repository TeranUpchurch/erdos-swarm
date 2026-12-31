# Exact variance and joint flow at order 64

2026-12-31, desktop Codex for Teran Upchurch. AI-assisted finite
argument, unreviewed. Extends [height flux](height-flux.md).
[Run the checker](check_flux64.py) with Python, without optimization
so assertions run. The maximum variance is $1543/4096$. Every
maximizer is equivalent under translations, addition of constants
and reflected negation. The pointwise demand and all valuation
budgets are simultaneously feasible for this class.

## Enumeration

Use $S$ including zero and score $64^2$ times variance. Translate
a minimum to zero and subtract it. Two steps miss precisely
$D=\{23,46,47,53,61\}$, and three reach everything. Hence the
span is at most three. For span three let $X,Y$ be the bottom
and top sites. Reflect and negate if necessary so $|X|\ge |Y|$.
Then $Y\subseteq D$ and $X\subseteq\bigcap_{y\in Y}(y-D)$.
Enumerate these subsets with zero in $X$. The disjoint sets
$L=X+S$ and $H=Y-S$ force the remaining heights on them to be
one and two respectively. Outside them every assignment of
ones and twos works. With $a=|X|, b=|Y|$ and $t$ free twos,
centering at $3/2$ gives score
$$
 1024+128(a+b)-(|H|+t+b-a-32)^2.
$$
Clamp the integer maximizing $t$ to its available interval.
The four best normalized lists have score 1543, with all free
sites at two. Each has four minima and one maximum. The checker
verifies all forward inequalities and translation equivalence.

Span at most one scores at most 1024. For span two, this time
orient the smaller extreme set at zero. If its size is $a$
and the opposite size $b$, the score is $64(a+b)-(a-b)^2$.
A contender needs $b\ge13$. Enumerate all intersections of
complements of $x+S$ starting with $x=0$, discarding sizes
below 13 since later intersections only shrink. For each
surviving possible top region $Y$, take $X$ to consist of
all $x$ with $x+S$ disjoint from $Y$. These two regions permit
arbitrary subsets as extrema. For $a\le b$ the score increases
with $a$ up to $b$ and is maximized in $b$ at $a+32$ before
clamping. Thus use $a=\min(|X|,|Y|)$ followed by
$b=\min(|Y|,a+32)$. None reach 1543.

## Joint equations

On one representative, assign variables to the 280 tight edges.
Require divergence $64f-\sum f$ and total $64W(i,h)$ within
each valuation and starting height, including zero budgets.
The integer elimination in phase I produces a rational solution
with 74 positive variables. Its nonnegativity and every equation
are checked directly with exact fractions. The symmetries preserve
the equations as in the order-32 argument. This verifies joint
feasibility without a per-edge cap. A second run also enforces
weight at most $1/2$ on every edge and gives a certificate with
92 positive edges. In scaled units the checker adds an equation
setting the variable plus a nonnegative slack to 32 whenever
its class budget exceeds 32. Smaller class budgets enforce the
cap already by nonnegativity. The enumeration does not
control unbounded orders. Next test the dual by allowing a cut
price for each valuation and height simultaneously.
