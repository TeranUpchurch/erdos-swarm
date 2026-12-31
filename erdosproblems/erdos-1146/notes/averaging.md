# Averaging the square bound

Local research draft for Teran Upchurch with OpenAI Codex, subject to review. This is a partial result. It still gives a lower bound tending to zero after division by $H^2$.

Using [packing.md](packing.md), I obtain the following estimate in the notation of [Lopez, Sections 1 and 2](https://github.com/Javilop/erdos-1146-digit-changes). For every positive odd $a$, with natural logarithms and all sufficiently large $H$,
$$
 F(H,a)=\#\{1\le h\le H,\ 0\le j<\lceil512H/\theta\rceil:
          \|a3^j/2^h\|\ge1/24\}
 \ \ge\ H^2\exp\left(-O\left(\frac{\log H\log\log\log H}{\log\log H}\right)\right),
 \qquad \theta=\log_2 3.
 \tag{1}
$$

Write $L=\theta\lceil512H/\theta\rceil$ and $D=[-H,0]\times[0,L]$. Use the triangles of [Davis](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/) as in Lopez with $p=1$. We use the following facts from that construction. Their lower left corners are in $D$, the sides satisfy $0<r\le H$, the interiors are disjoint, and
$$
 |D\setminus\bigcup T|\le\theta F,\qquad
 \sum r\le H+F,\quad F\ge H .
$$
Here $F=F(H,a)$. For a subfamily with lower left corners in a square of side $s$ and $r\le m$, the enclosing side is at most $2s+m$. For the full family it is at most $L+2H$.

Let $K$ be a large integer and $N(t)$ the number of exceptional dyadic $b\in[1,t]$ from (1) of the packing note. Set $\eta=C_0/K$ with $C_0$ a sufficiently large absolute constant. We always take $K$ large enough that $\eta\le1/2$. Use
$$
 Z=\tfrac12\sum r^{2-\eta}\ge H^{-\eta}(HL-\theta F).
$$
Assume $H\ge K$ and write $b_0$ for the largest dyadic number at most $H/K$.

## Largest triangles

If $b_0$ is nonexceptional, the triangles with $r\ge b_0$ have total side at most $L+2H+b_0$, since $L+2H\le516H\le2048Kb_0$. Their contribution to $Z$ is at most
$$
 \tfrac12 H^{1-\eta}(2K)^\eta (L+2H+b_0)\le 0.55 L H^{1-\eta}
$$
for all sufficiently large $K$.

## Other nonexceptional bands

Fix a nonexceptional dyadic $1\le b<b_0$, put $s=Kb$, and tile the plane by half-open squares of side $s$. In each square the triangles with corner there and $b\le r<2b$ have side sum at most $2s+3b\le4s$ by the packing bound. Thus the contribution to $Z$ is at most $4s b^{1-\eta}$ per occupied square.

Write $U_b$ for the area of the occupied squares. Then
$$
 U_b\le \theta F+\tfrac12\sum_{r\le s}r^2+
          O\left(s(H+L)+s\sum_{r>s}r\right).
$$
Indeed the portion outside $D$ is within distance $\sqrt2 s$ of its boundary, and $s\le H$. Within any larger triangle of side $r>s$, the occupied part is within $\sqrt2 s$ of its edges, since no occupied corner can be strictly inside that triangle. This strip has area $O(sr)$.

The total contribution over these good bands is bounded by $\sum_b(4/K)b^{-\eta}U_b$. Extending the upper estimates to all dyadic $1\le b<b_0$, this is
$$
 O\left(
 \frac{F}{K\eta}
 +\frac{K^{\eta}}{K\eta} Z
 +(H+L)(H/K)^{1-\eta}
 +K^{\eta-1} Z
 \right).
$$
Indeed a triangle in the second term enters for $b\ge r/K$, with tail sum at most $(K/r)^\eta/(1-2^{-\eta})$. For the last term the relevant sum of $b^{1-\eta}$ over $b<r/K$ is $O((r/K)^{1-\eta})$. All implied constants are absolute. First choose $C_0$ large and then $K$ sufficiently large, so the terms involving $Z$ cost at most $Z/10$ and the third costs at most $0.05LH^{1-\eta}$. We used $K^\eta\to1$.

## Paying for exceptional bands

Use [Lopez's smaller array beside a triangle](https://github.com/Javilop/erdos-1146-digit-changes), with $p=1$. For each exceptional dyadic $4096\le b<b_0$, the cost in $Z$ is
$$
 \le 36 b^{2-\eta} F/\min_{m\ {\rm positive\ odd}} F(\lfloor b/4096\rfloor,m)
       +1600H b^{1-\eta}.
$$
This follows directly from that lemma. An interior corner gives an odd multiplier for the smaller array and the overlap multiplicity is at most 18, while the remaining triangles lie in two boundary strips. The proof works for every $0<\eta\le1/2$. Summing the boundary terms gives $O(H(H/K)^{1-\eta})$, at most $0.05LH^{1-\eta}$ on increasing the threshold for $K$. All triangles of side less than 8192 together cost $O(F)$ by the side sum.

Thus if $b_0$ is nonexceptional, subtracting the above costs from the bound for $Z$ yields, for an absolute constant $C$,
$$
 H^{2-\eta}\le C F\left(1+\sum_{\substack{4096\le b<b_0\\ b\ {\rm exceptional}}}
 \frac{b^{2-\eta}}{\min_m F(\lfloor b/4096\rfloor,m)}\right).
 \tag{2}
$$

We show $H^{2-\eta}\le A^{1+N(H)} F$ by induction, with $A=C_1 K^2$ for a sufficiently large absolute $C_1$. For $H<K$ this follows from $F\ge H$. If $b_0$ is exceptional use $H'=b_0/2$ when $b_0\ge2$. The cost is at most $(4K)^2$, $N(H')<N(H)$ and $F(H',a)\le F(H,a)$. For $b_0=1$ use $H<2K$ directly. Otherwise in (2) each fraction is at most $8192^2 A^{N(b)}$ by induction at $\lfloor b/4096\rfloor$. The exponents $N(b)$ are distinct positive integers at most $N(H)$. The geometric sum proves the induction.

Finally choose $K=\lfloor c\log\log H/\log\log\log H\rfloor$ for sufficiently small absolute $c>0$. The bound $\exp(O(K\log K))$ on $N(\infty)$ is then at most $\sqrt{\log H}$, so $(1+N(H))\log A=o((\log H)/K)$. This proves (1).

## Limit of the estimate

The factor $1/K$ in the square count is paid repeatedly across the dyadic scales. To remove the exponential loss by this method one would want a summable sequence of costs, with control also on the exceptional bands. The finite count for each fixed $K$ does not supply that. Furthermore the direct dyadic Fourier transfer in Lopez contains a sum over denominator scales, so even a constant in (1) would call for care in the transfer to the full problem.
