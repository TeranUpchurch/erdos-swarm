# A negative criterion from the patterns of nonzero signed digits

Update. [The pattern barrier](pattern-barrier.md) proves that the unedited family always has logarithmic dimension. The bound below holds but does not improve the earlier ambient logarithm on this family.

Research draft for Teran Upchurch with OpenAI Codex. This changes [Gaussian rounding](gaussian-converse.md) by counting translated digit patterns instead of the number of shifts. It is a sufficient test. There is no example meeting it asymptotically yet.

Take $(p,q)=(2,3)$ or $(3,2)$ and $p\nmid a$. Let $[t]\in[-1/2,1/2)$ denote the centered representative modulo one. Set
$$
 b(h,l)=[a q^l/p^h],\qquad c(h,l)=p b(h,l)-b(h-1,l)
$$
for $h\ge1$, $l\ge0$, setting both arrays to zero for $h\le0$. The signed digits $c$ are in $\{-1,0,1\}$ and a nonzero digit requires $|b|\ge1/(2p)$. For $H\ge2$ let
$$
 \epsilon=\min(1,H^{-2}\#\{1\le h\le H,\ 0\le l<3H:c(h,l)\ne0\}).
$$
On the $H$ by $H$ rectangle $1\le h\le H$, $0\le l<H$, consider the single family of subsets
$$
 \{(h,l): c(h-i,l+j)=\sigma\},\qquad
 0\le i\le H,\quad 0\le j\le2H,\quad \sigma=\pm1.
$$
Let $d$ be its VC dimension, the largest number of sample sites at which every yes/no pattern occurs as a trace of this family. Then
$$
 h_{2H}\ll\sqrt{\epsilon d\log(2/\epsilon)}. \tag{1}
$$
In particular if the product inside the root tends to zero the full problem has a negative answer by the cyclic reduction. This can improve the previous logarithmic loss when there are few independent patterns compared with $\log H$. Uniform expansion would force $d\gg1/(\epsilon\log(2/\epsilon))$ on every such array.

## Covering the digit family

Use uniform probability measure on the rectangle. The family includes the empty set and some nonempty set, so $d\ge1$. Its indicators have squared $L^2$ norm at most $\epsilon$. For $0<\tau\le1$ a maximal $\tau$-separated subfamily of indicators in $L^2$ is a net of size at most $(C/\tau)^{Cd}$.

Here is an elementary proof of the size estimate. If its size is $M\ge2$, take $n=\lceil3\tau^{-2}\log M\rceil$ independent uniform sites. With positive probability all traces are distinct, since each pair agrees everywhere with probability at most $\exp(-n\tau^2)$. If $n<d$ then $\log M\le d$. Otherwise the trace bound proved in [drop patterns](drop-patterns.md) gives $M\le(en/d)^d$. Writing $v=\log M/d$ yields $v\le\log(C\tau^{-2}v)$, hence $v\ll\log(2/\tau)$ by $\log v\le v/2$.

## From digits to phases

Take $N=2^{2H}$ and, at each site, round $Z=b(h,l)$ to a nearest multiple $\alpha$ of $1/N$ so that $N(Z-\alpha)=[NZ]$. It is nonzero modulo one since $\|Z\|\ge3^{-H}>1/N$. For $s=p^i q^j\le N$,
$$
 [sZ]=b(h-i,l+j)=\sum_{u=0}^{H-1}p^{-1-u}c(h-i-u,l+j).
$$
The recursion terminates at height zero. Thus these functions and the zero function have norm at most $\sqrt\epsilon$ by the triangle inequality applied to signed digits. Each signed digit is a difference of two indicators in the family. To approximate every phase to error $O(\tau)$, use indicator nets at precision $\min(1,\tau p^{u/2})$ for the $u$th term, taking the zero function alone once the precision reaches one. The weighted sum of errors is $O(\tau)$. The total log cardinality of the product net is $O(d\log^2(2/\tau))$. A sharper bound at the needed scales comes from using the norm bound. Stop instead at precision $\sqrt\epsilon$ using zero, so only $O(1+\log(\sqrt\epsilon/\tau))$ terms are used when $\tau\le\sqrt\epsilon$.

Put $\tau_j=2^{-j}\sqrt\epsilon$, $j\ge0$. Thus the log cardinality at precision $O(\tau_j)$ is at most
$$
 C d(j+1)(\log(2/\epsilon)+j).
$$
The correction $(s/N)[NZ]$ needs only a mesh of spacing $2^{-j}$ on $[0,1]$ since the fixed function $[NZ]$ also has norm at most $\sqrt\epsilon$. This only adds $O(j+1)$ to the log count. Exponentiation by $e^{2\pi i t}$ is Lipschitz, so the same bounds hold up to absolute constants for the complex functions $1-e^{-2\pi i s\alpha}$, including zero for $s=0$.

## Chaining

Use the independent two-dimensional Gaussian coefficients at the sites as in Gaussian rounding, with weight $1/H$ per site. Repeated characters cause no problem since distinct sites get independent coefficients. At fixed $x$, the increments $f(x)-f(x-s)$ are Gaussian linear forms on the above complex functions rotated pointwise by $e^{2\pi i x\alpha}$. Their canonical distance is the $L^2$ distance of the functions. Start every chain at zero, and for each shift follow one approximant at each successive precision. The forms converge in mean square, and the maximum over finitely many shifts converges in mean. Each link at level $j$ has standard deviation $O(\tau_j)$ including the initial link, and the number of possible links is at most the product of the two adjacent net sizes. The exponential moment bound for Gaussian maxima gives total expected maximum at most
$$
 C\sqrt{\epsilon d}\sum_{j\ge0}2^{-j}\sqrt{(j+1)(\log(2/\epsilon)+j)}
 \ll\sqrt{\epsilon d\log(2/\epsilon)}.
$$
The denominator in the integrated level-set estimate stays bounded below by the same nontrivial-character argument as in Gaussian rounding. This proves (1).

The open step is arithmetic. Sparse arrays could still have large VC dimension. An upper bound for their trace counts strong enough to use (1) would need to exploit the specific relation between neighboring rows, or a construction controlling the patterns.
