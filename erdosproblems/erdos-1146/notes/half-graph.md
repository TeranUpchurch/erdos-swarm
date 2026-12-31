# A half-density criterion with linear error

Research draft for Teran Upchurch with OpenAI Codex. This removes the height parameter from [forbidden sums](forbidden-sums.md). It uses only a balanced distance, a Fourier second moment, and an antisymmetric random series.

Let $M=2^k$, $S=S(M)$ including zero and $h=h_k$. For $m\ge1$ let $\alpha_m$ be the largest density of a set $A$ in $\mathbb Z/M$ with
$$
 (A+A+1)\cap mS=\varnothing .
$$
These are independent sets in the Cayley sum graph with edge condition $a+b+1\in mS$ and loops forbidden in the independent set. For background on this graph convention see [Alon's discussion of Cayley sum graphs](https://www.tau.ac.il/~nogaa/PDFS/sumset.pdf). We claim
$$
 \tfrac12-\alpha_m\asymp \min(1,mh)
 \tag{1}
$$
with absolute constants. In particular it is enough to separate $\alpha_1$ uniformly from half. The graph uses just the original shifts and a fixed reflection, with no choice of the reflection center.

## Expansion gives an upper bound on independence

If $A$ is admissible, $(-1-A)+mS$ avoids $A$. From density $a=|A|_0$ the odds can grow by at least $1+h$ per step as in [forbidden sums](forbidden-sums.md). For $a>0$ this gives $a\le 1/(1+(1+h)^{m/2})$. Since $h\le2$ this proves the lower bound on the gap.

## Most reflections distinguish the distance

For small $h$, take the balanced directed distance $f$ of [vertex-distance.md](vertex-distance.md), with range in $[0,r]$, $r=\lfloor 1/(16h)\rfloor$, variance $V\gg r^2$, and $f(x+s)-f(x)\le1$ for all $s\in S$. Each nonconstant normalized Fourier coefficient has absolute value at most one. Indeed a nontrivial character takes value $-1$ on some power of two through $M/2$, and the mean absolute difference of $f$ along that shift is at most two by zero mean and the one-sided bound.

For $f_0=f-\mathbb E f$ set $C(d)=\mathbb E_z f_0(z)f_0(z+d)$. Parseval gives $\mathbb E_d C(d)^2=\sum_{\alpha\ne0}|\widehat f(\alpha)|^4\le V$. As $x$ varies uniformly, $d=2x+1$ is uniform on the odd residues. Thus except for $O(1/V)$ of $x$, $C(2x+1)\le V/2$. For such a good $x$ and uniform $t$, the difference
$$
 D_t(x)=f(x+t)-f(-1-x+t)
$$
has second moment at least $V$. Since $|D_t(x)|\le r$, there are absolute $p,\eta>0$ such that $\Pr_t(|D_t(x)|\ge\eta r)\ge p$ for every good $x$.

## A random series without a logarithmic loss

Choose fixed $1-p<q<1$. Let $t_i$ be independent uniform translations and $a_i$ independent uniforms on $[0,1]$, all independent. Set
$$
 g(x)=(1-q)\sum_{i\ge0} q^i a_i D_{t_i}(x).
$$
This converges absolutely. We have $g(-1-x)=-g(x)$ and $g(x+s)-g(x)\le2$ for every $s\in S$. The second term of the difference uses the same forward inequality after reflection. Nonnegativity of the coefficients matters here.

At a good $x$, condition on the translations and let $i$ be the first index with $|D_{t_i}(x)|\ge\eta r$. It exists almost surely. Conditional also on all other coefficients, the probability of $|g(x)|\le m$ is at most $2m/((1-q)q^i\eta r)$ by varying $a_i$. Averaging over $i$ gives $O(m/r)$ since $\sum_i ((1-p)/q)^i$ converges. The exceptional points cost $O(r^{-2})$. Therefore for some realization the proportion in $[-m,m]$ is $O(m/r)$.

Take $A=\{g>m\}$. Antisymmetry gives its density at least $1/2-O(m/r)$. If $a,b\in A$ and $a+b+1\in mS$, moving from $-1-b$ to $a$ in $m$ steps increases $g$ by more than $2m$, impossible. This proves (1), using the trivial upper bound on the gap for the remaining parameter range.

The argument gives a large independent set. It does not make the complementary set independent, so it does not give a vertex deletion bound to make the whole graph bipartite.

## Exact directed separator interpretation

Write $R(x)=-1-x$ and draw directed edges $x\to x-s$ for $s\in mS$. Reflection reverses edges. Then $1-2\alpha_m$ is exactly the smallest density of a reflection-invariant deletion set after which **no** surviving $x$ is strongly connected to $R(x)$.

Indeed for an independent set $A$, delete everything outside $A\cup R(A)$. The two sets are disjoint because zero is a shift. An edge from $A$ into $R(A)$ would violate independence. In the other direction take the acyclic directed graph of strongly connected components after deletion. Reflection pairs distinct components and reverses this order. Fix any topological numbering increasing along edges. Choose the vertices whose component number is larger than that of their reflected component. This chooses exactly one of each surviving pair. It is closed under outgoing edges on the surviving graph since the component number cannot decrease and its reflected number cannot increase. This proves independence and the exact formula.
