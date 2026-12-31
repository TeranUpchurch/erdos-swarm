# Exponentially long intervals of unit multipliers

Research draft for Teran Upchurch with OpenAI Codex. This strengthens the prime cases of [dilates.md](dilates.md) using [exponential thinning](exponential.md). It leaves the question of a contradiction open.

On $\mathbb Z/p^d$ write $S_n=\{0\}\cup\{p^i q^j:0\le i<d,\ 0\le j<n\}$, with $p,q$ equal to 2 and 3 in either order, and let $h$ be the minimum normalized expansion ratio for $S_n$.

Suppose $h\to0$. For any integers $t\to\infty$ with $t\le n/16$ and $h\log t=o(1)$ there is a set $B$ of density between $1/40$ and $1/4$ such that
$$
 |(B+S_{n-t})\setminus B|_0\ll h\log t,\qquad
 \left|\left(\bigcup_{|j|\le a} q^j B\right)\setminus B\right|_0
 \le a/(2t)\quad(a\ge1).
 \tag{1}
$$
One may therefore take $t=\min(\lfloor n/16\rfloor,\lfloor\exp(h^{-1/2})\rfloor)$, or even $\exp(o(1/h))$ subject to the ceiling on $t$. The ceiling matters when $h$ is especially small.

## Thinning over either prime

The proof of [exponential thinning](exponential.md) applies to $S_n$ at both primes. The construction of the distance uses only positive expansion, zero and commutativity. For $s=p^{d-b}$, $1\le b\le d$, a negative jump has size at most $(p-1)b$ since $-s=(p^b-1)s$. In a block of length $p^l$, $1\le l\le b$, mark the negative jumps of magnitude greater than $4(p-1)l$. Each gap has net positive increment at most $(p-1)l$ by base-$p$ expansion. Thus half the total marked magnitude is bounded by the negative part of the full increment, also when the last scale wraps to zero. Averaging gives a tail first moment at most $2p^{-l}$. Hence each pure-power increment has bounded second moment as before.

For the positive weight $F$ in that proof the nontrivial $p$th roots of unity are at distance at least $\sqrt3$ from 1. This gives the same $O(h^2)$ bound on the sum of squared coefficients at each exact $p$-adic order. Revealing the base-$p$ digits in the autocorrelation gives conditional differences of mean zero bounded by those sums. The conditional moment bound still holds by bounding the exponential on $[-w,w]$ by the chord between its endpoints and taking conditional expectations. All subsequent arguments are independent of the prime.

Choose the product length $r=\lceil C\log t\rceil$ with $C$ a sufficiently large absolute constant. We get a seed $U_0$ with density $0<u_0\le1/(16t)$ and relative gain $O(h\log t)$ for $S_n$. By taking a union of translates until reaching $1/(8t)$, each adding at least $u_0/2$ by averaging, obtain a set $U$ with
$$
 1/(8t)\le u=|U|_0\le1/(4t),\qquad
 e=|(U+S_n)\setminus U|_0\ll u h\log t=o(u).
$$

## Flatness on the classes needed for collisions

For $0\le i<j<t$, let $s=\min(d,v_p(q^{j-i}-1))$. By binomial expansion $s\le 2+v_p(j-i)$, so $p^s\le 9t\le n$. The image of $4 S_n$ modulo $p^s$ is the entire quotient. Indeed for $p=3$ the powers of 2 cover the units since the order modulo $3^s$ is $2\cdot3^{s-1}$ for $s\ge1$. A residue divisible by 3 is the sum of 1 and a unit. For $p=2$ and $s\ge3$, the powers of 3 cover the residues $1,3\bmod 8$ by their order $2^{s-2}$. Subtract an integer between 0 and 7 to reach $1\bmod8$. The subtracted integer is a sum of at most three binary powers. The smaller moduli follow by binary expansion alone. The order formulas follow by successively cubing $4=1+3$ or squaring $9=1+8$, which raises the respective valuation by exactly one at each step.

One must control the size of $U+4S_n$ to use this observation. A small one-step gain by itself would not justify that bound. Use the depth **four** version of exponential thinning when choosing $U_0$ above, with $4rh=o(1)$. The union construction then gives $|U+4S_n|_0\le u(1+O(h\log t))$. From a class of maximal conditional density $u_{\max}$, translation by some element of $4S_n$ reaches each other class bijectively. Thus $u_{\max}\le |U+4S_n|_0$. The mean square of the class densities is at most $u u_{\max}\le(1+o(1))u^2$, uniformly in every required modulus.

## Union of dilates

Take $B=\bigcup_{i=0}^{t-1}q^{-i}(U+w)$ for a uniform $w$. By the intersection identity in [dilates.md](dilates.md), the mean intersection of two distinct copies equals the mean square just bounded. Therefore the expected density of $B$ is at least
$$
 tu-\binom t2 (1+o(1))u^2\ge 1/8-(1+o(1))/32.
$$
Every realization has density at most $1/4$. Choose one of density at least $1/40$. Since $q^iS_{n-t}\subseteq S_n$ for each index used, the additive boundary costs at most $te\ll h\log t$. Moving the interval of powers by any $|j|\le a$ adds at most $2a$ copies in total, of density at most $2au\le a/(2t)$. This proves (1).

## Limit of a mixing argument

Even if $t$ is of order $n$, the construction controls only one growing interval of powers, with a cost proportional to its length divided by $t$. A random walk spending order $d$ separate translations can still accumulate substantial error. A direct inequality exploiting the common boundary across all powers is needed to finish this approach.
