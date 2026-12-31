# Positive local mass suffices for the comparison obstruction

This extends [tile rigidity](tile-rigidity.md) to approximate couplings and distributions of arbitrary support. Fix $m\ge1$ and $\delta>0$. Write $B_m$ for residues expressible using at most $m$ signed smooth steps. Suppose a probability law $\lambda$ gives some translate of $B_m$ mass at least $\delta$. There exist $\eta>0$ and $C<\infty$ depending only on $m,\delta$ such that the shifts $d$ admitting a self-coupling with
$$
 \Pr[d+h-h'\in S]\ge1-\eta
$$
lie, apart from at most $C$ exceptions, in $S+\{z:\operatorname{ord}(z)\le C\}$. Subtract the center of the translate from both coordinates so the mass is on $B_m$.

## A dense progression lemma

For fixed $\alpha>0$, any list of $L$ distinct successive terms of an arithmetic progression with at least $\alpha L$ terms in $B_m$ has bounded $L$ in terms of $\alpha,m$. Indeed let $I$ be their indices. The number of ordered quadruples in $I$ with $i+j=l+p$ is at least $|I|^4/(2L)$ by Cauchy–Schwarz. Thus at least $\alpha^4 L/4$ indices $i$ have at least $\alpha^4 L^2/4$ completions, since each index has at most $L^2$. Apply the ratio argument in the bounded progression lemma of tile rigidity with frequent threshold $\alpha^4 L/(24|R|)$. Every magnitude in these popular indices must lie in $RN$ or in $R$ times the frequent magnitudes. Otherwise the number of completions is at most $\alpha^4 L^2/8$. There are boundedly many possible popular residues, proving the claim.

## First return and clearing a denominator

Use the stationary Markov chain of the chosen coupling, calling an edge valid when $h_{i+1}=h_i+d-s_i$ with $s_i\in S$. Take $J=\lceil4/\delta\rceil$ and require $J\eta\le\delta/4$. A length-$J$ list of states has expected visits to $B_m$ on fully valid trajectories at least $J(\delta-J\eta)>1$. Hence for some $1\le l<J$ one has $ld\in B_{2m+J}$ by subtracting two visits. Work separately at each such $l$.

Choose a fixed length $L$ larger than the dense progression bound for $\alpha=\delta/2$. Require also $L\eta\le\delta/8$. Call a state short if $lh\in B_M$ for
$$
 M=Jm+L(2m+2J).
$$
On any valid trajectory, starting at a visit to $B_m$, the next $L-1$ states are short by $lh_{i+1}=lh_i+ld-ls_i$.

## The same step persists between visits

Use fixed shortest signed representations for $ld$ and for $lh$ at each short state. Partition the equality
$$
 ld+lh_i-lh_{i+1}-l s_i=0\pmod N
$$
into minimal vanishing sublists after including carries, treating $l s_i$ as **one term** when nonzero. Lengths and carry multiplicities are bounded solely in terms of $m,J,L$. The same [unit equation theorem](https://arxiv.org/abs/math/0409604) gives a finite ratio set $R$ after adjoining the primes dividing $l$ to the allowed primes.

Call a magnitude frequent if it appears in the short-state representation of $lh$ with unconditional probability at least $\tau$, counting nonshort states as having no terms. There are at most $M/\tau$ frequent magnitudes. Use the marking rule of tile rigidity on $ld$ with these frequent magnitudes and $N$. Completely marked values of $ld$ are bounded in number and have at most $l$ preimages each.

Otherwise exclude trajectories on which any short state among the $L$ states has a magnitude in $Rv$ for an unmarked magnitude $v$ of $ld$. By stationarity their probability is at most $L(2m+J)|R|\tau$, which we make at most $\delta/8$. On remaining valid trajectories, every edge between short states uses the same $s_i$. Indeed the unmarked terms must all occur in the unique minimal sublist containing the single term $-l s_i$. No other terms are possible in that sublist, so the unmarked signed sum determines $l s_i$ as an integer.

Expected visits on trajectories surviving both exclusions are at least $3\delta L/4$. Choose one with at least $\delta L/2$ visits. From the first visit onward it is a progression with a fixed step $d-s$. Extend that progression backwards to length $L$ without losing any visits. By the dense progression lemma its terms cannot all be distinct, hence $d-s$ has order below $L$. This proves the assertion after summing the bounded exceptional counts over $l$.

This forces any law intended to add unboundedly many shifts away from every bounded quotient, with errors tending to zero, to have vanishing mass in every translate of each fixed signed ball. The remaining possibility is a diffuse law and is not excluded here.
