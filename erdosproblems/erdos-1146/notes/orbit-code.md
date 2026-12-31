# Almost independent multiplier labels with a common additive boundary

Working research note on Erdős #1146 for Teran Upchurch with OpenAI Codex. This is a necessary condition for a failure of either prime case, with an explicit limitation of the entropy argument. The idea of extracting a finite Bernoulli process from an action is related to [Abért and Weiss](https://arxiv.org/abs/1103.1063). The proof below is a direct finite construction. The control on the simultaneous additive boundary is essential here.

Let $G=\mathbb Z/p^d$ with $p,q$ equal to 2 and 3 in either order. Take $S_n,h$ as in [long-dilates.md](long-dilates.md). Suppose $d=o(n)$ and $h\to0$. We use the convention that all sizes are densities.

## Claim

For any integer $m\to\infty$ with $h m=o(1)$, there is a **single deterministic** set $B$ with the following properties. Label each point by
$$
 W(y)=(1_B(q^j y))_{0\le j<m}.
$$
Then for uniform $y$ the distribution of $W(y)$ is within $O(e^{-c m})$ in total variation of $m$ independent fair bits, and
$$
 |(B+S_n)\setminus B|\ll hm.
 \tag{1}
$$
The constant $c$ can be any fixed positive number, by changing the implied constants. Consequently the expected number of coordinates $j$ at a uniform destination $y$ for which **some** $s\in S_{n-m}$ has $W_j(y-s)>W_j(y)$ is $O(hm^2)$. If $hm^2=o(1)$, then simultaneously for every $s\in S_{n-m}$,
$$
 W(y-s)\le W(y)\quad\text{coordinatewise}
 \tag{2}
$$
except at a fraction $O(hm^2)$ of destinations. This last fact uses $q^j S_{n-m}\subseteq S_n$ and that multiplication by $q$ is a permutation. The ordering is one-sided.

## Poisson labels

Use [exponential thinning](exponential.md) at depth four as in [long-dilates.md](long-dilates.md), with product length $\lceil C m\rceil$ for a sufficiently large fixed $C$. This gives a nonempty $U$ of density $u\le e^{-A m}$ with $|U+4S_n|\le(1+O_A(hm))u$, for any prescribed fixed $A>0$. Since $h\ge 1/(2d)$, $m=o(d)$, so $m<n/16$ eventually.

For every possible translate $w\in G$ choose an independent Poisson count with mean $(\log 2)/(u\#G)$, where $\#G=p^d$ is the cardinality. Let $B$ be the union of the translates $U+w$ with positive count. Each fixed point is covered with probability $1/2$. By summing the boundary over all chosen copies with multiplicity,
$$
 \mathbb E_B |(B+S_n)\setminus B|\le (\log 2)\,|(U+S_n)\setminus U|/u\ll_A hm.
$$

For a list of points $y_i$, the tests for coverage use the sets of centers $D_i=y_i-U$. The joint bits can be coupled to independent bits of the same marginals at cost at most
$$
 3(\log 2)u^{-1}\sum_{i<j}|D_i\cap D_j|.
 \tag{3}
$$
Indeed at every center belonging to two or more tests, independently resample the count for every occurrence. For multiplicity $b\ge2$, the probability of any positive old or new count there is at most $(1+b)(\log 2)/(u\#G)$ and $1+b\le3\binom b2$. All new tests are independent. The statement allows repeated points.

## Two starts with the same randomness

Take two independent uniform points $y,z$ and the combined list $q^j y,q^j z$ for $0\le j<m$. Across the two starts each mean intersection in (3) is $u^2$. Within one start the difference of the two points is uniform on the subgroup of multiples of $p^s$, where $p^s\le9m\le n$ by the valuation computation in [long-dilates.md](long-dilates.md). The mean intersection is the mean square of the densities of $U$ in the classes modulo $p^s$. This is at most $(1+O_A(hm))u^2$ by the depth-four bound and the complete quotient coverage in that note. Thus (3) costs $O(m^2 u)$ in expectation for the entire list.

For a fixed realization of $B$ let $\pi_B$ be the distribution of $W(y)$. Testing the event that the two words agree gives
$$
 \mathbb E_B\sum_v(\pi_B(v)-2^{-m})^2
 =\Pr[W(y)=W(z)]-2^{-m}\ll m^2u.
$$
Cauchy–Schwarz bounds the expected total variation distance by $O(m\sqrt{2^m u})$. Take $A$ large enough and use Markov on this distance and on the boundary to obtain both assertions for a single realization.

## Why this does not yet contradict the orbit size

The argument with just one start gives an averaged label law close to uniform even for much longer words, as long as the overlap error is small. It is invalid to lower bound the information in a fixed labeling from this law alone. For instance a random word shared by every point has a uniform unconditional distribution and a point mass conditional on that word. The second-start calculation pays $2^m$ in passing from squared error to squared total variation. In the proved range, $2^m<p^d$, so the deterministic support bound is consistent with the conclusion. For $m>\log_2(p^d)+1$ every deterministic law has total variation at least $1/2$ from uniform. At that length $hm$ cannot tend to zero by the translation lower bound on $h$.

A different use of the conclusion would be to prove that an approximately uniform label word compatible with the shift identity $W_j(qy)=W_{j+1}(y)$ for $j<m-1$ cannot satisfy (2) with so few exceptional destinations. That assertion is not proved here.
