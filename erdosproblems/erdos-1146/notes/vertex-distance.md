# The cost of spreading over scales

Working draft for Teran Upchurch with OpenAI Codex. This is a conditional estimate for Erdős #1146, using the vertex problems of [vertex-corners.md](vertex-corners.md). It does not require any hypothesis on the digit counts.

Suppose that none of the three simpler vertex problems has a sequence with $n\to\infty$, $d=o(n)$ and $H_p(d,n)\to0$. Then for an absolute $c_*>0$ the minimum normalized expansion on $\mathbb Z/2^k$ satisfies
$$
 h_k\ge c_*/\sqrt{1+\log k}.
$$
Thus in particular failure at rate $o(1/\sqrt{\log k})$ would imply failure of at least one of the three vertex problems. The lower bound still permits failure at slower rates.

## An incoming gradient estimate

On a finite cyclic group or the circle, use a real function $g$ and a finite family $T$ of shifts including zero. Suppose
$$
 g(y)-g(y-s)\le e(y)\quad(s\in T)
$$
with $e\ge0$. Suppose expansion by $T$ and $-T$ is at least $c$ times density times complementary density on all sets in the finite group, with $0<c\le1$. In the circle case let $g,e$ be trigonometric polynomials of degree at most $D$ and require this expansion for unions of at most $D$ arcs, up to null sets. Then
$$
 \operatorname{Var}g\ll c^{-2}\mathbb E e^2.
 \tag{1}
$$
For a median $a$ put $u=(g-a)_+$ and $v=(a-g)_+$. Upper levels of $v$ expand under $T$ into the corresponding upper levels of $v+e$. Integrating with weight $2t\,dt$ for $t>0$ gives $(c/2)\mathbb E v^2\le2\mathbb E ve+\mathbb E e^2$. Upper levels of $(u-e)_+$ expand under $-T$ into those of $u$. Hence $(c/2)\mathbb E (u-e)_+^2\le2\mathbb E ue$. Both inputs have density at most one half. On the circle $\{v>t\}=\{g<a-t\}$ and $\{(u-e)_+>t\}=\{g-e>a+t\}$ are admissible by the degree bound. The two inequalities, $\|u\|_2\le\|(u-e)_+\|_2+\|e\|_2$ and Cauchy–Schwarz prove (1).

## A distance function of large variance

Take a minimizing $X$ of density $x$, with $h=h_k$ small and $\epsilon=h x(1-x)$. We need a distance with variance bounded below independently of $x$. If $x>1/2$, reflect the exterior of $X+S(N)$ to obtain an input of density $z=1-x-\epsilon$ with gain at most $\epsilon$.

When $x>1/2$ take a subset $U$ of the reflected exterior minimizing the ratio $|U+S(N)|/|U|$ among its nonempty subsets. Its ratio is at most $1+\epsilon/z\le1+2h$, and $|U|_0\le1/2$. For $x\le1/2$ take $U=X$, also with this minimal-ratio property among its subsets. In either case the growth argument of [distance.md](distance.md) yields $|U+jS(N)|_0\le(1+2h)^j u$ where $u=|U|_0$. Put $r=\lfloor1/(16h)\rfloor$. Thus $|U+rS(N)|_0\le 1.2u$.

Take $a=\lceil1/u\rceil$ independent uniform translates of $U$ and let $W$ be their union. For two independent uniform test points $w,w'$, the expected product $|W|_0(1-|W+rS(N)|_0)$ is bounded below by a positive constant. Indeed, conditional on $w'$ being outside all enlarged translates, the first original translate still has density $u$. To give a constant bound, integrate over $w$ the conditional probability it lies in any original translate. Conditional on $w'$ being outside, the translates are independent and the single-translate probability $p(w)$ has mean $u$ and maximum at most $u/(1-1.2u)\le 2.5u$. Then $1-(1-p(w))^a\ge ap(w)/(1+ap(w))\ge ap(w)/5$. The conditioning event itself has probability at least $(1-1.2u)^a\gg1$. Fix a realization with the product bounded below.

Use the distance from $W$ truncated at $r$. Now $\operatorname{Var} f\gg r^2$, every smooth positive increment is at most one, and $\mathbb E_w|f(w+s)-f(w)|^2\le2r$ for each allowed $s$, by zero mean and the range bound. Use the probability distribution $\nu$ of the squared nonconstant Fourier coefficients of $f$ normalized by its variance. Each smooth shift through $N$ has $\mathbb E_\nu\|s\alpha\|^2\ll h$.

## Stronger prime windows

Use $L=p^d$, $R=2^n$, $J=2^{\lfloor n/2\rfloor}$, and $mLR\le N$ as in [the vertex windows](vertex-corners.md). For uniform $w$ set
$$
 g_w(i)=\frac1R\sum_{a=0}^{R-1} f(w+m(i+aL)),\qquad 0\le i<L.
$$
At a destination $i$ a step $s\in S(JL)$ from residue $i-s$ wraps by some $0\le j\le J$. Thus the mean over the stack shifted forward by $j$ periods is at most $g_w(i-s\bmod L)+1$. Telescoping the stack averages gives the incoming error
$$
 e_w(i)=1+\frac1R\sum_{a=0}^{J-1}
 |f(w+m(i+(a+R)L))-f(w+m(i+aL))|.
$$
Since $mLR$ is allowed, $\mathbb E_{w,i}e_w(i)^2\ll1+r(J/R)^2$. By the hypothesis there are $c>0$ and $\delta>0$ such that $H_p(d,\lfloor n/2\rfloor)\ge c$ whenever $n$ is sufficiently large and $d\le\delta n$. By reflection the same holds for negative shifts. Apply (1). Orthogonality in $w$ gives
$$
 \mathbb E_w\operatorname{Var}_i g_w(i)
 =\operatorname{Var}f\int |D_R(Lm\alpha)|^2(1-|D_L(m\alpha)|^2)\,d\nu.
$$
The prime windows from the previous note therefore satisfy
$$
 \nu(A(m,L,R))\ll_c h^2+h\,2^{-n}.
 \tag{2}
$$

## Real windows

Use $L=2^n\le N$ and the step function on the circle taking value $f(w+i)$ on cell $i$. The incoming error for shifts in $L^{-1}S(L)$ is at most $1+|f(w+i+L)-f(w+i)|$ on that cell. Convolve both the function and this error with the same Fejér kernel of degree less than $2^{d+2}$ as in the real window proof. The inequality persists by positivity, and the squared error averaged over $w$ and the circle is $O(r)$ by Jensen. The polynomials and their difference have the required degree for (1), and reflection preserves the class of unions of arcs. Using the real window variance bound of the previous note gives
$$
 \nu(A_\infty(d,n))\ll_c h
 \tag{3}
$$
whenever $n$ is large and $d+2\le\delta n$, decreasing $\delta$ if needed.

## Summation

Apply the triangle construction to each frequency sampled according to $\nu$. The expected uncovered area is $O(h k^2)$ by the individual shift bounds, and the expected number of triangles is $O(1+h k^2)$ by the preceding-site count. Thus all bounded sides together cost $O_{c,\delta}(1+h k^2)$ in expected area. For each remaining dyadic band $B\le k$ the nonorigin triangles are covered by the prime-window choices of [vertex-corners.md](vertex-corners.md), using $n=\lfloor B/2\rfloor$. By (2) their expected area is
$$
 O_{c,\delta}((h^2+h\,2^{-\lfloor B/2\rfloor})k^2).
$$
There is at most one origin triangle per frequency. By (3) and the same subdivision of the origin band as in the previous note, its expected area in that band is $O_{c,\delta}(h B^2)$. Summing the estimates and comparing to the domain area $k^2/2$ gives
$$
 1\ll_{c,\delta} k^{-2}+h+h^2(1+\log k).
$$
This proves the stated conditional estimate, after absorbing the finitely many small orders.
