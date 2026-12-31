# A barrier to lowering the Gaussian cost by digit complexity

Research draft for Teran Upchurch with OpenAI Codex. This limits [the digit pattern test](digit-patterns.md). The logarithmic loss can return even if one first edits the signed array. The proof converts similarity of two translates into a different numerator in [the earlier digit test](gaussian-converse.md).

## A built-in set of shattered sites

The unedited dimension $d$ in the pattern test is always $\gg\log H$ for large $H$. Put $t=\lfloor\log_p H\rfloor$. By the order formulas explained in [long dilates](long-dilates.md), $a q^j$ for $0\le j<H$ realizes every residue congruent to $a$ modulo 8 for $p=2$, and every unit for $p=3$, modulo $p^t$.

For $p=3$, prescribe any digits in $\{0,1\}$ above the units place in a balanced ternary expansion of length $t$, using units digit 1. The centered remainder of each prefix is exactly the indicated partial sum by the geometric series. Thus $c(h,j)$ for $2\le h\le t$ realizes every pattern of positive ones on the sites $(h,0)$ by varying $j$. For $p=2$ let $b_i$ now denote ordinary binary bits indexed from zero. The centered remainder modulo $2^h$ is the ordinary remainder minus $2^h b_{h-1}$. Subtraction gives $c(h,j)=b_{h-2}-b_{h-1}$ for $h\ge2$. On disjoint bit pairs above the first three bits one may set $(1,0)$ or $(0,0)$ freely, proving the assertion. The matching upper bound follows by the number of shifts.

## Removing the bottom rows does not suffice

Allow **any** edited signed array with values in $\{-1,0,1\}$ differing in at most $\xi H^2$ entries of the original rectangle of height $H$ and width $3H$. Write $d'$ for the VC dimension of its translated family. There exist $0\le j<j'<H$ for which the two translated signed arrays on the $H$ by $H$ sample rectangle have mismatch fraction
$$
 \lambda\le C\exp(-c\log H/\max(1,d'))+2\xi
$$
when measured on the originals. Indeed if all edited pairs have squared $L^2$ distance at least $\tau^2$, the packing estimate in digit patterns, applied to both signs with precision $\tau/8$, gives $H\le(C/\tau)^{C\max(1,d')}$. Squared distance dominates mismatch probability. Passing back to the originals costs at most $2\xi$ for any pair. This proof uses just translates in the second index.

Put $v=v_p(q^{j'}-q^j)=O(\log H)$ by the same order formulas and let $a'=a(q^{j'}-q^j)/p^v$. At each translated column $l$ subtract the centered arrays. By the signed recursion the difference at height $h$ is the convolution in height of the digit differences with weights $p^{-1-u}$ for $u\ge0$. These weights sum to at most one. Jensen and summation show that the sum of squared centered differences over the sample rectangle is at most $4\lambda H^2$. At $h>v$ the centered difference modulo one is $a' q^l/p^{h-v}$ modulo one. Thus for $B=\lfloor H/3\rfloor$ and large $H$,
$$
 F_p(B,a')\le 4\cdot24^2\lambda H^2.
$$
All its indices fit since $B+v\le H$ and $3B\le H$. In particular if $\xi\log H=o(1)$ and $d'=o(\log H/\log\log H)$, the older test already gives a negative answer on a new numerator.

More generally even when $\xi=0$, a lower bound $F_p(B,a')\ge\delta B^2$ uniform over numerators forces packing of $H$ signed translates at distance $\gg\sqrt\delta$. Hence an entropy estimate at that precision still counts at least $H$ possibilities. This explains why controlling only typical patterns is delicate. The argument has not produced the required sparse numerators or ruled them out.
