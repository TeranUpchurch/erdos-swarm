# Projecting a small boundary in Erdős #1146

Research notes for Teran Upchurch, developed with OpenAI Codex. Partial result only. No claim of priority or of a solution.

We use [Cinna Davis's cyclic reduction and projection argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/erdos-essential-component-research.md). We keep a variable density in the projected group to estimate how much the expansion ratio changes. The important case is when the full group has a much smaller ratio than the subgroup being removed.

## A projection inequality

Let $G$ be finite abelian and $S$ contain zero. Use relative sizes in each group. Write

$$
 h(G,S)=\min_{0<|X|<|G|}
 \frac{|X+S|/|G|-\alpha}{\alpha(1-\alpha)},\qquad \alpha=|X|/|G|.
$$

Let $D$ be a proper nontrivial subgroup and $\pi:G\to G/D$. Write
$a=h(D,S\cap D)$, $b=h(G/D,\pi S)$ and $L=\log(1+a)$. Suppose both constants are positive. For an arbitrary nontrivial $X$ put $v=\alpha(1-\alpha)$ and $\lambda=(|X+S|/|G|-\alpha)/v$. Then

$$
 5\lambda<L\quad\Longrightarrow\quad
 \lambda\ \ge\ b\left(1-\frac{4v\lambda^2}{(L-5\lambda)^2}\right).
 \tag{1}
$$

In particular, for $\lambda\le L/10$ one has $b\le\lambda/(1-4\lambda^2/L^2)$. The loss is cubic in $\lambda$ for fixed $a$. All projected shifts are retained.

### Proof

Assume $\lambda\le b$, since otherwise (1) holds immediately. For each coset let $p$ and $y$ be the fractions occupied by $X$ and $X+S$. Sample the coset uniformly. Define

$$
 B(t)=\Pr(p>t),\quad C(t)=\Pr(y>t),\quad
 W=\int_0^1(B(t)-\alpha)^2\,dt .
$$

Within each coset $y\ge g(p)=p+a p(1-p)$. Between cosets, the set where $y>t$ contains the sum of the set where $p>t$ and $\pi S$. Thus

$$
 C-B\ge b B(1-B),\qquad
 \lambda v=\int_0^1(C-B)\ge b(v-W).
 \tag{2}
$$

Here $\int B=\alpha$ and $\int B(1-B)=v-W$. In particular $R=C-B-\lambda B(1-B)$ is nonnegative with integral $\lambda W$.

Define $F(t)=\int_0^t(B(s)-\alpha)\,ds=\mathbb E[\min(p,t)-pt]$. This function is concave with both endpoints zero. The last formula gives $0\le F(t)\le t(1-t)$ and $\mathbb E F(p)=W$ by interchanging the integrals. Write $w(t)=F(t)/(t(1-t))$ in the open interval.

For $0<p<1$ and $p\le t<1$, concavity gives $F(t)\ge F(p)(1-t)/(1-p)$. Consequently

$$
 \int_p^y w(t)\,dt \ge
 \frac{F(p)}{1-p}\log(1+a(1-p))\ge L F(p).
$$

The last inequality uses concavity of the logarithm. The bound also holds for $p=0,1$ since $F(p)=0$. Averaging and using $w\le1$ gives

$$
 LW\le \int_0^1 (C-B)w
 \le \lambda\int_0^1 B(1-B)w+\lambda W .
 \tag{3}
$$

Two elementary bounds finish the estimate. First, integration by parts gives

$$
 \int_0^1 w=\int_0^1(B-\alpha)\log((1-t)/t)\,dt\le 2\sqrt W .
$$

The boundary terms vanish by the bound on $F$. The squared logarithm integrates to at most four by dropping the negative cross term. Second, $\|w\|_2\le4\sqrt W$. Indeed $w=F/t+F/(1-t)$, and integrating $F^2/t^2$ by parts gives $2\int FF'/t$ with vanishing boundary terms. Cauchy–Schwarz gives $\|F/t\|_2\le2\sqrt W$, and reflection gives the other half.

Since $B(1-B)\le v+|B-\alpha|$, (3) gives $(L-5\lambda)W\le 2\lambda v\sqrt W$. If $W=0$ use (2) directly. Otherwise divide and square, obtaining

$$
 W\le 4\lambda^2 v^2/(L-5\lambda)^2 .
$$

Substitution into (2) proves (1).

### Application and limitation

Write $h(k,m)$ for the ratio in $\mathbb Z/2^k$ using all the residues of $0$ and $2^i3^j\le2^m$, for $m\ge k$. Taking $D$ of size $2^r$, $1\le r<k$, gives

$$
 a=h(r,m-k+r),\qquad b=h(k-r,m).
$$

Indeed nonzero shifts divisible by $2^{k-r}$ divide down to exactly the indicated shifts. With $\lambda=h(k,m)$ one obtains

$$
 h(k,m)^{-2}\le h(k-r,m)^{-2}+100/\log^2(1+h(r,m-k+r)).
$$

For $\lambda>L/10$ this is immediate. Otherwise use (1) and $1-(1-z)^2\le2z$ for $z=4\lambda^2/L^2$. A uniform positive lower bound on $h(k,k)$ would give the required expansion at half density. Iterating this estimate alone accumulates a cost for every block removed. Even for $r=1$, where $a=2$, the resulting upper bound on the inverse square grows with $k$.

## Simultaneous coverage from both sides

Here is a separate necessary condition for failure of #1146. Write $S_k$ for the actual shifts up to $2^k$, including zero. Consider nonempty sets $X,Z$ modulo $2^k$ with $(X+S_k)\cap Z=\varnothing$. Write $E$ for the remaining points, $x,z,\epsilon$ for the three respective densities, and minimize

$$
 \mu=\epsilon/(xz)
$$

over such pairs. Call the minimum a record if it is smaller than all earlier finite minima. If #1146 fails, the cyclic reduction gives half-sized sets with boundary tending to zero. Taking $Z$ to be the complement of their sumsets gives records tending to zero, since each finite minimum is positive by the shift $1$.

Take a minimizing pair at a record with $k\ge8$, $\mu\le1/32$. Put $d=\lfloor\log_2 k\rfloor$, $q=2^d$, and let $T$ consist of the shifts in $S_k$ divisible by $q$. Then

$$
 \frac{|E\setminus((X+T)\cap(Z-T))|}{2^k}
 \ \le\ 25\mu\epsilon^2 .
 \tag{4}
$$

Thus even after excluding all shifts whose power of two is below $q$, all but a proportion at most $25\mu^2/4$ of the boundary is reached from **both** sides. This conclusion concerns record pairs, whose density need not be one half.

### Proof

Write $x_i,z_i,e_i$ for the three fractions in class $i$ modulo $q$, and average uniformly over classes. The shifts in $T$ divide down to $S_{k-d}$. The record property gives $R_i=e_i-\mu x_i z_i\ge0$, including when a class has one side empty. It also gives

$$
 \overline R=-\mu\operatorname{Cov}(x_i,z_i)
 \le \tfrac12\mu V,\qquad V=\operatorname{Var}(x_i)+\operatorname{Var}(z_i).
$$

Inside class $i$ the part of $E$ hit by $X+T$ has relative size at least $\mu x_i z_i$. Indeed replace $Z$ within that smaller problem by the whole complement of $X+T$, which only increases the available exterior. If either input fraction is zero the bound is trivial. The same argument with reversed roles and negated shifts works for $Z-T$. Hence the left side of (4) is at most $2\overline R$.

Let $P$ be the projection of $S_k$ modulo $q$. Then $P\cup(-P)$ is the whole group. For $d\ge3$, the powers of three have order $2^{d-2}$ modulo $2^d$ and do not contain $-1$ by reduction modulo eight. For the order, $3^2-1$ has valuation three at two, and each subsequent squaring adds exactly one by factoring the difference of squares. Thus signed powers give every odd class. Multiplying by $2^l$ gives the other nonzero classes, and $(d-1)+2^{d-2}\log_2 3<k$ ensures these representatives fit. In particular $|P|\ge q/2$.

For $u_i=x_i$ use $P'=P$, and for $u_i=z_i$ use $P'=-P$. Then $u_{i-s}-u_i\le e_i$ for $s\in P'$ by translating within the two classes. For fixed $s$ the difference has mean zero, so its mean absolute value is at most $2\epsilon$. Negating $s$ preserves this mean, so the bound holds for every $s$. Averaging over $s$ gives $\mathbb E |u_i-\bar u|\le2\epsilon$.

For a fixed source $i$, average $u_i\le u_{i+s}+e_{i+s}$ over $s\in P'$ to obtain $u_i\le\bar u+6\epsilon$. For a fixed destination, averaging $u_i\ge u_{i-s}-e_i$ gives $u_i\ge\bar u-4\epsilon-e_i$. Consequently

$$
 e_i\le \mu(x+6\epsilon)(z+6\epsilon)+R_i
 \le 2\epsilon+R_i ,
$$

using $\mu\le1/32$, $x+z\le1$ and $\epsilon=\mu xz\le\mu/4$. Therefore $|u_i-\bar u|\le6\epsilon+R_i$. Multiply the inequality by $|u_i-\bar u|$ and average, using $|u_i-\bar u|\le1$ in the remainder term. This gives $\operatorname{Var}(u_i)\le12\epsilon^2+\overline R$. Hence $V\le24\epsilon^2+\mu V$, proving (4).

### The two orders of addition

For any of the points $e$ covered on both sides choose $s,t\in T$ with $e-s\in X$ and $e+t\in Z$. Put $w=s+t$ modulo $2^k$. Then $w\notin S_k$. For every representation $w=u+v$ with $u,v\in S_k$ the point $e-s+u$ belongs to $E$. It cannot be in $Z$ because it comes from $X$ by $u$, and it cannot be in $X$ because $v$ takes it into $Z$. In particular $e-s+t$ is a second distinct point when $s\ne t$. If $s+t\le2^k$ as integers, the larger shift divided by the smaller cannot equal $1,2,3,8$, since the sum would then be respectively $2,3,4,9$ times the smaller. The cutoff matters for this exclusion.

Counting representations alone encounters a bounded example even for the actual shifts. Take $q=2^d$ as above and $w=5q$, with $n=k-d$ odd and at least five. There are exactly three unordered representations modulo $2^k$ in $S_k$. For ordinary sums equal to $5q$ with both summands divisible by $q$, division gives $1+4$ and $2+3$. Otherwise both summands have the same valuation $f<d$ at two. Dividing by $2^f$ gives $3^a+3^b=5\cdot2^{d-f}$. One exponent is zero by reduction modulo three. The valuation of $1+3^b$ at two is one or two by reduction modulo eight. The only possibility is $1+9=10$.

For a wrapped sum $2^k+5q$, the right side is prime to three since $n$ is odd. One summand is a power of two and both exceed $5q$, so this power is divisible by $8q$. The other summand has valuation exactly $d$ and on division by $q$ is a power of three congruent to five modulo eight, which is impossible. Thus a count required to grow for *every* admissible sum cannot work. It remains possible that a minimizing pair forces many other sums.

## A test of the direct parity argument

Splitting instead into even and odd inputs, let their occupied fractions be $\alpha+d,\alpha-d$ and set $m=k$. In each class the even shifts give the smaller problem. Hence the fraction of the whole group reached only by odd shifts satisfies

$$
 0\le \ell\le \lambda v-h(k-1,k-1)(v-d^2).
$$

At a new minimum $\lambda<h(k-1,k-1)$ one needs $\ell<h(k-1,k-1)d^2$. The shift $1$ alone forces $|d|\le\lambda v$. This makes the allowable excess small but gives no lower bound on it.

The following model shows why counting shifts and covering low residues do not suffice. It is **not** the shift family of #1146. Use binary positions $0,\ldots,k-1$, let $s=\lceil\log_2 k\rceil$, and take as shifts

* zero, single powers of two and sums of two distinct powers of two below $2^k$,
* every $2^i u<2^k$ with $1\le u<2^s$.

There are order $k^2$ shifts, order $k$ odd shifts, and all residues occur modulo $2^s$. Doubling embeds the preceding shift family. Select the largest odd number $n=2t+1$ of positions available in $0,s,2s,\ldots<k$, starting at zero. Assume $t\ge1$. Let $X$ consist of the words with at most $t$ ones at the selected positions. This gives exact half density.

Adding a single power can increase the selected count by at most one. Adding $2^i u$ changes at most one selected digit in the window of $s$ positions starting at $i$. The carry above it can create at most one more selected one, including when the addition wraps modulo $2^k$. Thus every output has count at most $t+2$. Conversely any word with count $t+1$ or $t+2$ can be brought back to $X$ by clearing one or two selected ones outside position zero. Enough are available since $t\ge1$. Subtracting the corresponding even shift does this exactly.

Thus even shifts alone cover the full output, while

$$
 \ell=0,\qquad |d|=\frac{\binom{2t}{t}}{2^{2t+1}}>0,\qquad
 \frac{|X+S|-|X|}{2^k}=
 \frac{\binom n{t+1}+\binom n{t+2}}{2^n}=O(n^{-1/2}) .
$$

The last estimate follows from the central binomial coefficient bound. The example does not establish that these sets minimize expansion, or that the same behavior is possible for powers of three. It rules out an unconditional positive lower bound for the extra odd contribution under these size, nesting and residue conditions.

In fact the model permits exact simultaneous coverage. For $t\ge3$ let $Z$ consist of the words with at least $t+3$ selected ones. Each boundary word with $t+1$ or $t+2$ selected ones can be taken into $Z$ by setting two or one selected zeros outside position zero. Indeed the numbers of such zeros are at least $t-1$ and $t-2$ respectively. The reverse move to $X$ was already shown. Both moves use shifts divisible by $2^s$, hence by $2^d$. Thus (4) can have zero left side even when the boundary tends to zero in this model. Its shift family lacks the full sequence of powers of three. The simultaneous coverage estimate alone does not settle the original problem.
