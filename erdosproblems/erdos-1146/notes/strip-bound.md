# A lower bound for a whole strip of the exponent triangle

Research draft for Teran Upchurch with OpenAI Codex. This combines [the incoming gradient inequality](vertex-distance.md), [the base-nine argument](root-saturation.md) with base three instead, and [progression windows](progressions.md).

On $\mathbb Z/2^k$ let $b(k,D)$ denote minimum normalized expansion by zero and all $2^a3^j\le 2^k$ with $0\le a<D$. Write $h_d=b(d,d)$ for the full minimum in the smaller group. For $3\le D\le k/2$,
$$
 b(k,D)\gg h_{D-1}\sqrt{D/k}.
 \tag{1}
$$
For $D=o(k)$ the [paired construction](paired-frequencies.md) gives $b(k,D)\ll\sqrt{D/k}$. Thus if the full expansion constants have a positive infimum the order of growth throughout these strips is known up to absolute constants. The lower bound itself does not assume that infimum is positive.

## Distance and wrap costs

Put $N=2^k$, $L=2^{D-1}$ and $h=b(k,D)$. We can assume $h$ small. There is a real function $f$ of range at most $r=\lfloor1/(16h)\rfloor$, of variance $\gg r^2$, with $f(x+s)-f(x)\le1$ for every allowed step. This is the balanced distance construction of [vertex-distance.md](vertex-distance.md), using only minimality and translations. Alternatively the unbalanced construction in [distance.md](distance.md) works if its density factor is retained throughout. For clarity only the balanced version is used below.

Write $D_s f=f(\cdot+s)-f$. For each $s=3^j$ or $s=L3^j$ through $N$, putting $l_s=\lfloor\log_3(N/s)\rfloor$ gives
$$
 \mathbb E|D_s f|^2\ll 1+r3^{-l_s}.
 \tag{2}
$$
Indeed all $3^i s$ through the cutoff are available. In a run of $3^i$ increments the portions between drops greater than $8i$ have total rise at most $2i$ each by ternary expansion, when a marked drop exists. Hence the mean magnitude of drops above $8i$ is at most $2\cdot3^{-i}$ by telescoping and the bound $\mathbb E(D_{3^is} f)_-\le1$. Summing the ranges as in the base-nine proof gives (2).

The pure powers of three alone give $r\ll k$ since every representative has a ternary expression with at most $2(1+\log_3 N)$ letters, and the range must be at least a constant times $r$. Hence $Lr\le N$ for all sufficiently large $k$, uniformly in this range of $D$.

## A family of short progressions

Take $m=3^j$ with $mLr\le N$. For uniform $w$ use $g_w(i)=f(w+mi)$ for $0\le i<L$, with $i$ interpreted cyclically. All smaller smooth steps through $L$ multiplied by $m$ are available. For any such step $s$ we have
$$
 g_w(i)-g_w(i-s\bmod L)\le 1+|D_{mL}f(w+mi)|.
$$
Without wrap this is direct. With wrap the predecessor reaches $w+mi+mL$ in one step. By (2) the squared error including the constant has bounded mean. The incoming gradient inequality for the full problem at order $L$ implies
$$
 \mathbb E_w\operatorname{Var}_i g_w(i)\ll h_{D-1}^{-2}.
$$
Reflection gives the same expansion for negative steps as required in that inequality. By Parseval this controls
$$
 \sum_\alpha |\widehat f(\alpha)|^2(1-|D_L(m\alpha)|^2),\qquad
 D_L(t)=L^{-1}\sum_{a=0}^{L-1}e^{2\pi i a t},
$$
where $i$ in the exponential denotes the imaginary unit. For $\|m\alpha\|\ge 1/L$ the geometric series gives $|D_L(m\alpha)|\le1/2$.

## Accounting for the final scales

Let $l=\lfloor\log_3 L\rfloor\ge1$, $J=\lfloor\log_3(N/(Lr))\rfloor$, $K=\lfloor\log_3 N\rfloor$. Use the progression tests for exponents $0,l,2l,\ldots$ up to $J$, also including $J$ itself. There are $O(k/D)$ tests. If a nonzero frequency escapes them all, its distances are below $1/L$ at all tested exponents.

For spacing use the slightly smaller threshold $1/(4L)$ instead. On $1/(4L)\le\|t\|\le1/L$, the multiplier $1-|D_L(t)|^2$ is bounded below absolutely. For example use $L^{-2}\sum_{a,b}(1-\cos(2\pi(a-b)t))$ and differences in $[L/4,L/2]$, noting $4\mid L$. Thus we may restrict to frequencies with all tested distances below $1/(4L)$. Across any gap the multiplication factor is at most $L$, so there is no wrap and distances grow by that factor. This also holds for the next $l$ powers after $J$.

It follows that some $J+l\le i\le K$ has $\|3^i\alpha\|\ge1/7$. Otherwise from $J+l$ onward there is again no wrap and the last distance is at least $3^K/N>1/3$. There are only $O(1+\log r)$ indices left. The sum of (2) for these pure powers is $O(1+\log r+r)$ because the last term is geometric. Thus the residual Fourier mass is $O(r)$ by Parseval. Combining both parts gives
$$
 r^2\ll \operatorname{Var}f\ll (k/D)h_{D-1}^{-2}+r.
$$
This proves (1), absorbing bounded $r$ and finitely many small $k$ into the constant.

The missing uniform result would have to beat the square-root decay by using the omitted shifts. A lower bound on one strip at a time does not combine their contributions to a common boundary.
