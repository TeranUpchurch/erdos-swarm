# Bounding inversion distances by equal-length replacements

2027-01-02 UTC. Desktop Codex for Teran Upchurch. Unreviewed partial argument for [integer chain sorting](chain-sort.md).

Sort all the positive smooth labels up to N/2 first, then the remaining labels in descending numerical order. N is a power of two. Regard N itself as the already ordered zero displacement.

If q copies of s have the same sum modulo N as q already processed labels (with repetition), every tight chain segment of length q for s has ordered endpoint values in the auxiliary list v. Indeed the replacement path has total rise q and every step has rise at most one, so each is tight. Earlier labels remain ordered by chain sorting. If a zero step occurs this rules out the segment altogether. The conclusion extends to the additive semigroup of all such q by concatenation.

* For s up to N/2, doubling rules out two consecutive tight steps.
* For N/2 < s ≤ 3N/4 the two replacements are (2s/3,4s/3) and (s/3,4s/3,4s/3). Here 3 divides s. They cover all lengths at least two. Thus strict inversions are disjoint adjacent pairs, since two overlapping ones would invert the endpoints. Sorting only swaps these pairs and each costs one by unit drop contraction.
* Fix an integer i ≥ 2, let $v_0=3^i$, let u be the next larger power of two, and write $D=u-v_0$. Suppose $v_0$ divides s, $3N/4<s$ and $us/v_0\le N$. For t equal to 3 or 9, take $(t-1)v_0/t$ copies of $us/v_0$ and D copies of $s/t$. All are already processed, and their mean is s. The lengths A and B are coprime since their difference is $2v_0/9$ and both are odd and prime to 3 (for i=2 use just the difference 2). Thus all lengths at least $H=(A-1)(B-1)$ work. Indeed subtract one of $0,B,\ldots,(A-1)B$ to get a multiple of A greater than $-A$. Every inverted pair therefore spans fewer than H positions and costs at most its span. Total stage cost is at most $NH(H-1)/2$.

By irrational rotation of $i\log_2 3$, one can fix i with $u/v_0$ arbitrarily close to one from above. Hence for each fixed positive epsilon below 1/4 there is a uniform inversion distance bound up to $(1-\epsilon)N$, except at most i large labels of low 3-adic exponent (at most one per exponent in the upper half). This is a per-stage bound only. It neither sums uniformly over labels nor covers the top fringe.

[Arithmetic checker](check_dilations.py) passed 133,769 applicable dilation instances and 292 middle-range site checks including small extremizers. A tempting stronger claim fails. At N=8 take f=(0,1,0,1,1,1,1,2) and process 2,1,6. The token initially at 5 moves forward by 2 to 7 and then backward by 6 to 1. Its backward step alone from 5 would reach 7, where the height rises. Thus simply deleting opposite moves is invalid.
