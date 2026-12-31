# Comparing translates without quotienting

For integer admissible $g$ compare it to $h(x)=g(x+r)+t$ with arbitrary shift and integer offset. Both children $l=\min(g,h),u=\max(g,h)$ retain all labels on the original group. Put $A=g-l,B=h-l$. By preservation of pointwise sums and sums of squares, the parent variance minus average child variance is $L=(\mathbb E A)(\mathbb E B)$. For each shift $s$ the analogous decrease of mean squared increments is $\mathbb E[A(x)B(x+s)+B(x)A(x+s)]$ by expansion.

Fix $T\subseteq S$ containing zero. Write $b(g)=\mathbb E(\max_{s\in T}g(x+s)-g(x))$. The maximum operator commutes with max and is subdistributive over min, so the average child gain is at most the parent gain. Thus $\Phi=3b-b^2$ has nonnegative decrease $P$ against the average child value by concavity and monotonicity on $[0,1]$.

A sufficient target is an absolute positive lower bound for the best $P/L$ among comparisons with $L>0$ at each nonconstant smooth node, for fixed full $T$. This would imply bounded variance by telescoping. Indeed positive losses are at least $1/N^2$ on the fixed group, so the probability of a nonconstant node tends to zero when constants are kept fixed. Variances are bounded for fixed order by the squared diameter. Individual branches can recur, so use finite depths with terminal values included.

[Exact test](check_translate_sort.py) checks depth four from normalized maximizing examples, choosing the best immediate ratio. The test does not establish a uniform bound. Next look for adverse nodes beyond these trees and compare against binary shifts alone.
