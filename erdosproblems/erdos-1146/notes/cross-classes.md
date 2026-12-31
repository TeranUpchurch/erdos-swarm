# An obstruction to removing the factor in the saturation bound

Research draft for Teran Upchurch with OpenAI Codex. This gives a negative answer to a proposed **local inequality**, not to Erdős #1146. It uses actual neighborhoods under the entire smooth family. It separates what can follow from the comparisons between different classes from what would need the internal shifts or additional assumptions on a minimizer.

## Result

Let $N=2^k$, $S=S(N)$ the full family including zero, and let $D=D(k)\ge3$ satisfy $2^D=o(\sqrt k)$. Write $L=2^D$. For every sufficiently large $k$ there exists a set $B\subseteq\mathbb Z/N$ of density between $1/5$ and $1/2$ up to $o(1)$, with these properties.

* Every class modulo $L$ has conditional density $\beta+o(1)$ for the **same** $\beta\in[1/5,1/2]$.
* In each such class, the conditional density of $(B+T)\setminus B$ is $o(1)$ uniformly, where $T$ consists of zero and all shifts $2^a3^j\le N$ with $a<D$.

For $3\le i\le D$, choose any nonempty proper collection of classes modulo $2^i$ and take $X$ equal to $B$ on those classes and empty elsewhere. Let $Y=X+S$ with **all** shifts. On every selected source class the density of $X$ is $\beta+o(1)$. On every unselected target class reached by at least one smooth shift from a selected class, the density of $Y$ is $\beta+o(1)$. Indeed every shift crossing the classes belongs to $T$, so the upper bound follows from $B+T$. Translation from one source gives the lower bound.

In particular take $i=3$ and select every even class. Both shifts $1$ and $3$ from each selected class lead to odd classes. The slacks $\delta$ of the set version of [saturation.md](saturation.md) tend to zero simultaneously, but the conditional source variances stay bounded below. There can be no bound $\operatorname{Var} F\le C\delta$ with absolute $C$ for those comparisons, even when the full expansion constraints are imposed on $X,Y$. At other depths one can select the classes whose bit $i-3$ is zero. Adding either $2^{i-3}$ or $3\cdot2^{i-3}$ flips that bit. The same $B$ works for all the choices, while $X$ depends on the selection.

## Exact truncated distance

Enlarge $X$ within the selected classes by adding all representatives divisible by $P=3^u$ with $u=\lfloor(3/4)\log_3 k\rfloor$, and all representatives below $H=2^{D+2P}P$. This costs at most $1/P+H/N+2L/N=o(1)$ in each selected class. Redefine $Y=X+S$.

Now $Y$ fills every selected class. For a representative $x\ge H$ nonzero modulo $P$, put $b=v_3(x)<u$. Choose $i\le a<i+2P$ so $2^a\equiv x/3^b\bmod 3^{u-b}$. This works because 2 generates the units modulo every power of three (the order modulo three is two and $v_3(4^{3^j}-1)=j+1$ by binomial expansion). Then $s=2^a3^b<H$, and $x-s$ is a nonnegative multiple of $P$ in the same selected class. All other selected points are already seeds.

In an unselected target class, contributions from those multiples reduce modulo $P$ to one of at most $2i(u+1)$ residues, allowing for wrap and for $3^b=0\bmod P$ when $b\ge u$. This adds at most $2D(u+1)/P+PL/N=o(1)$ by complete cycles. The short initial segment costs at most $|S|HL/N=o(1)$ since $|S|=O(k^2)$ and $H=2^{o(k)}$.

Put $f=0$ on $X$, $1$ on $Y\setminus X$, and $2$ off $Y$. This is exactly the directed distance truncated at two and satisfies $f(x+s)-f(x)\le1$. Every selected class has mean $1-\beta+o(1)$ and variance $\beta(1-\beta)+o(1)$. Every reached unselected class has mean $2-\beta+o(1)$. Thus (3) of the saturation note fails without a growing factor even for this distance.

## Ternary construction

Set $m=\lfloor k/2\rfloor$ so $Q=3^m$ satisfies $QL/N=o(1)$. On $\mathbb Z/Q$, let $w(z)$ be the sum of the $m$ ternary digits. Adding one power of three, including reduction modulo $Q$, increases $w$ by at most one. Hence every shift in $T$ increases it by at most $2^D$ since $2^a3^j$ is a sum of $2^a$ copies of $3^j$. This argument also works with any nonnegative summands of ternary digit sum at most $2^D$.

Write $\lambda=2^D/\sqrt m\to0$. Each level of $w$ has density $O(1/\sqrt m)$. Indeed its probability is a Fourier coefficient of the $m$th power of $(1+2\cos t)/3$ after centering the digits. The absolute value of this factor is at most $\exp(-c t^2)$ on $[-\pi,\pi]$ for some $c>0$, by Taylor expansion at zero and strict inequality elsewhere. Integration gives the bound.

Let $r=\lfloor\lambda^{-1/3}\rfloor$. Choose a lower level set $A$ of $w$ of density $u$ just reaching $1/(10r)$. Thus $1/(10r)\le u\le1/(10r)+O(1/\sqrt m)$ and $|(A+T)\setminus A|_0=O(\lambda)$, with sizes here normalized on $\mathbb Z/Q$.

## Accounting for an arbitrary dyadic wrap

One cannot simply reduce a ternary word modulo $N$ and assume that subtracting $N$ costs few ternary digits. Instead set
$$
 A_j=\bigcup_{v=0}^{j-1}(A-vN)\subseteq\mathbb Z/Q .
$$
Since $|A_r|_0\le ru<1/4$ eventually and $|A_1|_0=u$, some $1\le j<r$ satisfies
$$
 |A_{j+1}|_0/|A_j|_0\le r^{1/(r-1)}.
$$
As $A_j\cup(A_j-N)=A_{j+1}$, this handles subtraction of $N$ at small relative cost. For $V=A_j$ we have
$$
 \frac{|(V+T+\{0,-N\})\setminus V|_0}{|V|_0}
 \le r^{1/(r-1)}-1+O(r^2\lambda)=o(1).
$$
Indeed first pass to $A_{j+1}$ and then enlarge each of at most $r$ translates by $T$, costing at most $O(r\lambda)$ in absolute density. Divide by $|V|_0\ge u$.

If necessary take a union $W$ of translates of $V$ reaching density $\beta\in[1/5,1/2]$. While below $1/5$, a translate adds at least $4|V|_0/5$ by averaging. Thus $O(1/|V|_0)$ translates suffice, each with the same boundary cost. Consequently $|(W+T+\{0,-N\})\setminus W|_0=o(1)$.

Use representatives $0\le x<N$ and set $B=\{x:x\bmod Q\in W\}$. Every point of $B+T$ reduces modulo $Q$ into $W+T+\{0,-N\}$ since an addition wraps at most once. In any class modulo $L$, the representatives run through complete cycles modulo $Q$ followed by fewer than $Q$ terms, as $\gcd(L,Q)=1$. The discrepancy for any test on $\mathbb Z/Q$ is at most $QL/N$. This proves both properties uniformly.

## Extension to every $D=o(k)$

The following variant supersedes the restriction on $D$ above. Use the spaced digit idea of [thin-strip.md](thin-strip.md) on the ternary side. In the same $m$ digits sample positions $0,D,2D,\ldots<m$ and sum only those digits. Their number $n=\lceil m/D\rceil$ tends to infinity. A shift in $T$ occupies at most $D$ consecutive ternary positions since $2^a<3^D$. At most one sampled digit in that interval can increase, by at most two. Above the interval there is at most a single carry chain, resetting twos and increasing at most one further digit by one. Overflow is discarded. Thus the sampled sum increases by at most three. Its level masses are $O(1/\sqrt n)$ by the same integral. Repeat the entire tower construction with $\lambda=3/\sqrt n$. Since $QL/N=o(1)$ still holds, the two conclusions for $B$ follow.

For exact truncated distances take $P$ the largest power of three at most $\sqrt{Dk}$, so $D/P=o(1)$ and $P=o(k)$. The same $H$ works. To count cross residues, split at $b_0=\lfloor\frac12\log_3(P/D)\rfloor$. Exponents below this contribute at most $2Db_0$ residues. All larger ones give multiples of $3^{b_0}$ or their translates by $-N$. The total fraction is at most $2Db_0/P+2/3^{b_0}=o(1)$. This removes the logarithmic loss in the auxiliary construction.

## Consequence for the research direction

In the even-source example all odd target classes become populated at positive density. Its global boundary is large. It does not show that a minimizing pair or a distance of growing variance can exhibit this behavior. It also does not prove that a factor as large as $J$ is necessary. It excludes a constant substitute based on the indicated hypotheses. To exploit the actual shifts, an argument must also constrain the shifts divisible by $2^i$ or use a stronger global condition.
