# Fixed monotone tests on clipped profiles

2026-12-31, desktop Codex for Teran Upchurch. A limitation on the
[averaged comparison](power-unions.md#sharpness-for-the-averaged-two-translate-test)
for #1146. This does not construct a group example.

Use $k$ independent uniform translates from the subgroup, and apply
the same fixed increasing Boolean function to membership in the $k$
translated inputs and outputs. The resulting sets satisfy the required
shift inclusion. Write $u,v$ for their random densities. If the
original pair minimizes odds then
$$
 \mathbb E v-(1+\mu)\mathbb E u+\mu\mathbb E[uv]\ge0.
$$
The two means are $\mathbb E F(p),\mathbb E F(q)$, where $F(t)$
is the acceptance probability on independent Bernoulli inputs of
parameter $t$. The product term generally requires joint information.

For the clipped profile, for every fixed nonconstant increasing rule,
**even replacing the product term by the product of the means**
passes this inequality for sufficiently small $c$. Moreover for
actual translates with these moment asymptotics the difference in
the two product terms would be $o(c^2)$. This last assertion follows
because $0\le u\le kx$, $0\le v\le ky$, and, with $L$ the number of
accepted singletons, $|u-Lx|$ is bounded by $k$ times the sum of all
pairwise input overlap densities. Its expectation is $O_k(U)$,
and likewise for $v$ with $V$. Here $U,V=O(c^{3/2})$ as in the linked
note. For coordinate projections the densities are deterministic.

## Expansion of the test

Write $H(t)=F(t)-Lt=Ct^2+O_k(t^3)$ and
$I=\int_0^1 H'(t)(1-t)/t\,dt$. Keep $m$ fixed in $(0,1]$, $h=c^{3/2}/2$,
$d=(1+m)c/(1+mc)$ and $J=(1+m)\log(1+m)/m$. Then
$$
 \mathbb E H(p)=hI+o(h),\qquad
 \mathbb E H(q)-(1+m)\mathbb E H(p)
 =C m(1+m)c^2+o(c^2).
$$
For the first formula integrate the derivative against the unclipped
tail divided by $h$, dominated by $|H'(t)|/t$, then add the clipping
correction $O(c^2)$. For the second formula the unclipped difference
is $-m\int H'PQ=O_k(h^2\log(1/h))$ using the unclipped tails.
Clipping adds $H(c)+O_k(ch)$ and $H(d)+O_k(dh)$ to the respective
expectations by integrating $H'$ times one minus the tail.

Since $y-(1+\mu)x=-\mu xy$ and $m-\mu\sim mJh/c$, the residual
divided by $mc^2$ tends to
$$
 (1+m)(L(L-1)+C)+JI/4.
$$
Monotonicity gives $F(t)\ge1-(1-t)^L$. Hence
$H(t)\ge-\binom L2 t^2$ by the first two inclusion-exclusion terms,
so $C\ge-\binom L2$ and $I=\int_0^1 H(t)/t^2\,dt\ge-L(L-1)$.
For $L\ge2$ the limit is strictly positive since $J\le1+m$.
For $L=0,1$ we have $C\ge0$ and $I>0$ unless $H$ vanishes identically.
That exception is a coordinate projection and gives equality exactly.

Thus changing a fixed rule or taking any fixed finite family of these
averaged tests cannot by itself remove the obstruction. This argument
is not uniform in the arity. It also leaves open tests conditioned on
the shifts, which need not have independent memberships within a coset.
