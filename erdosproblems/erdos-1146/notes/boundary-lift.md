# A single projected cut suffices to compute the lift

Use the parent of order $n$, child of order $2n$, and the smaller-side expansion constant $c$ on the projected parent as in [coherent transport](coherent-transport.md). Write $\Gamma$ for parent neighbors. For each $P$ larger than half the parent, set $D=\Gamma(P)\setminus P$ and choose a nonempty $B\subseteq D$. Force
$$
 A=P\cap\Gamma^{-1}(B),
$$
where inverse neighbors are rows with at least one edge into $B$. Retain coherent pairs only and require $|P\setminus A|<n/2$. Write $p,e,a,b$ for the sizes of $P,D,A,B$ respectively.

The child constant is precisely the minimum of $c$ and all retained values
$$
 \frac{2e+a-b}{n-|2p-a-n|}.
$$
In particular a drop below $c$ requires, with $\sigma=e-c(n-p)\ge0$,
$$
 b-a>2\sigma-c(2p-n)+c|a-(2p-n)|,\qquad
 \sigma+c|a-(2p-n)|<ca.
$$

## Proof

Take any nontrivial child input and its actual neighborhood. The parent sources with at least one occupied lift form $P$, and the analogous targets form $\Gamma(P)$. Let $B$ consist of the targets having just one occupied lift. Because both vertical steps are available, $B\subseteq D$. Every row of $A$ must be singleton, and its bit agrees with all target bits after adding the carries.

Fill both lifts of every row in $P\setminus A$. This does not increase the output, and the ratio cannot increase because for a fixed output size $y$ the function $(y-x)/\min(x,2n-x)$ is nonincreasing in $x$. The resulting sizes are $2p-a$ and $2(p+e)-b$. Conversely, any coherent assignment on $A,B$ realizes the indicated input with output at most the indicated size. A whole-parent lift attains $c$.

If $p\le n/2$ or $p-a\ge n/2$, apply parent expansion to $P$ and $P\setminus A$ separately. The latter has neighborhood contained in $\Gamma(P)\setminus B$. The two smaller-side denominators add to the child denominator in these cases, precluding a drop. An empty $B$ also cannot improve on the parent. This proves the formula. The first strict inequality rearranges the ratio comparison. Parent expansion on $P\setminus A$ gives $b-a\le\sigma+c(a-(2p-n))$, proving the second.

[Direct checker](check_boundary_lift.py) compares with full subset enumeration through order 16, including 32 other label configurations of order eight. [Boundary scan](boundary_scan.py) rotates one member of $B$ to zero and uses masks. This skips no possible improvement because translating the child relabels the lifts and preserves the carries up to vertex bit changes.

The obstruction now involves only a majority cut close to optimal and an oriented subset of its exterior boundary. No scale-independent lower bound follows yet.
