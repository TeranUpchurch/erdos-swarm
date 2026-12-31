# A balanced profile surviving the scalar layer tests

2026-12-31, desktop Codex for Teran Upchurch. Limitation for #1146.
This is a continuous model of the density inequalities only.
There is no assertion of realizability by shifts in a finite group.

Take uniform $p$ in the unit interval and
$G_s(p)=e^s p/(1+(e^s-1)p)$. At time $s$ use occupancy $G_s(p)$.
Take step $t>0$ and subgroup and quotient odds parameter $a=e^t-1$.
Both local expansion tests are exact at every step: the vertical
map is $G_t$ and the tail at threshold $w$ is $G_s(1-w)$.
Write $F(s)=\mathbb E G_s(p)$ and set $1+\mu=F(t)/(1-F(t))$.
Then $\mu/a\to2/3$ at zero.

The full densities $F(nt)$ satisfy both the global minimum lower
bound at every step and the [successive layer upper comparison](sharp-prefix.md)
for every positive integer $n$. The reflected profile with
$1-G_t(p)$ as input has the same properties. Thus iteration of
these scalar bounds alone still permits a fixed relative drop.
The profile also satisfies the zero-slack trimmed inequality when
$a\le1$ on each side: pointwise the next gain divided by the first
is $(1+a)/((1+ap)(1+aq))\le K$ for $q=G_t(p)$, and the global
minimum lower bound applies to the next gain.

## Convexity of the logarithm of the odds

Direct integration gives
$$
 F(s)=\frac{e^s(e^s-1-s)}{(e^s-1)^2},\quad
 L(s)=\log\frac{F(s)}{1-F(s)}=s+\log A-\log B,
 \quad A=e^s-1-s,\quad B=(s-1)e^s+1.
$$
Both $A,B$ are positive for $s>0$. The removable value is
$F(0)=1/2$ and $L$ is odd. Expansion gives
$F(s)=1/2+s/6-s^3/180+O(s^5)$ and
$L(s)=2s/3+s^3/405+O(s^5)$. For $s>0$,
$$
 L''(s)=e^s A/B^2-B/A^2.
$$
This has the sign of $L(s)-2s/3$ by multiplying by $A^2B^2$.
The latter difference is positive near zero, hence has increasing
derivative there and stays positive: before a first positive zero
the derivative would be strictly increasing from zero. Thus $L$ is
convex on the positive axis and $L(s+t)-L(s)\ge L(t)$ for $s\ge0$.
This proves the one-step global odds inequality for every later
layer. The reflected sequence has densities $F((n-1)t)$ starting
at $n=0$ by symmetry. Its first increment in log odds is also $L(t)$.

## Upper comparison

$F'$ is the convolution of two copies of the standard logistic
density, by writing $G_s(p)$ as the logistic distribution function
at $s+\log(p/(1-p))$. That density is even and decreasing on the
positive axis. So is the convolution: express each density as an
integral of indicators of centered intervals and note that their
overlap is nonincreasing in displacement. Hence the forward gains
are nonincreasing. The reflected gains begin with two equal gains
and are then nonincreasing as well. This suffices since the layer
comparison factor $(1+\mu(1-x))/(1+\mu x)$ is at least one for
both starting densities $x\le1/2$.

The [union inequality](transport.md) (6) for $H=nS$ is also
consistent. Its lower side is the log odds inequality above.
On its upper side the output increment relative to the initial
output is at most the input increment relative to the initial
input by monotonicity of the gains, and $R'\le R$ on both sides.
