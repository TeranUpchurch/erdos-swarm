# An exact optimization for the excess over half a period

Working draft for Teran Upchurch with OpenAI Codex. Let $L=2^k=2P$, let $\Gamma$ be the semigroup from [forbidden sums](forbidden-sums.md) and put $D=(\Gamma\setminus\{0\})-L$. This is precisely the set of zero or a positive smooth number plus any element of $\Gamma$. In particular $0\in D$ and $D+\Gamma=D$.

For $T\subseteq\mathbb Z_{\ge0}$ put
$$
 N(T)=(T-D)\cap[0,P).
$$
Then the maximum in the forbidden-sum problem satisfies
$$
 W_L=P+\max\{|T|-|N(T)|:(T+T+1)\cap D=\varnothing\}.
 \tag{1}
$$
The diagonal is still included. In particular proving $W_L=P$ would amount to proving that every such $T$ can be matched injectively to $[0,P)$ by subtracting elements of $D$. It would suffice for the full conjecture to bound the maximum excess by $O(P)$.

## Exact splitting

Use high elements $P+x$ for $x\in T$ and low elements $P-1-y$ for $0\le y<P$. Two low elements never conflict. A high pair has sum plus one equal to $L+x+x'+1$ and a mixed pair gives $L+x-y$, which is positive. Thus all allowed low elements may be taken at once and there are $P-|N(T)|$ of them. This proves (1). The matching statement follows from Hall since every subset of a feasible $T$ is feasible.

Every maximizing $T$ is closed under subtracting $\Gamma$ while staying nonnegative. Adding a missing $x-g$ for $x\in T,g\in\Gamma$ preserves feasibility by $D+\Gamma=D$, including the diagonal, and does not increase $N(T)$. Thus at a maximizer one can compute the entire neighborhood by subtracting **only a single smooth number or zero**, because in $x-y=s+g$ the point $x-g=y+s$ already belongs to $T$. The formula with all of $D$ must still be used for arbitrary subsets.

## A minimal strict violation

If there is a strict violation of Hall, take one minimal by inclusion. Then $|N(T)|=|T|-1$, every nonempty proper subset has at least as many neighbors as points, and each neighbor is reached by at least two sources. Indeed deleting any element leaves an admissible set of size $|T|-1$ whose neighborhood can neither shrink below that size nor grow. In particular deleting any one source leaves a matching covering the entire neighborhood. A minimal violation need not be downward closed.

For any $Y\subseteq[0,P)$, counting sources with all neighbors in $Y$ reduces the problem to finding a large independent subset of those sources. In a recursive search one may also bound the additional excess by the unmatched source count in **any** matching to unused targets, ignoring conflicts among the sources. Each matched source contributes at most zero after paying for its distinct target. This bound is valid at a partial choice even if the matching is not maximum.

## Exact computation

[check_tail_hall.py](check_tail_hall.py) uses the same high and low coordinates with integer bitsets. It computes membership in the semigroup by binary splitting the multiplicity of each generator. The search covers vertices below $kL/2$ by the binary bound in the forbidden sums note. At a node it colors the compatibility graph greedily, pairing reversed low targets with incompatible high sources when possible and adding further mutually incompatible candidates to that color. A feasible choice takes at most one of each color. The recursive search processes the colors in reverse order and prunes only if the resulting upper bound cannot improve the incumbent. It independently checks the final set against the semigroup bitset.

The default run reproduced the earlier ten orders and gave $W_{2048}=1024$ with 1,916 eligible high elements and 593 search nodes. The search budget raises an exception when exceeded.

## Direct certificates for larger orders

The node caps at 4,096 can be bypassed by reassigning the high vertices among $P$ color classes. Start one class at each low vertex. A high vertex can enter a class when it conflicts with every member. If there is just one incompatible high member, try displacing that member into a new class. A path of such displacements through distinct classes can be applied backwards. This is a search heuristic. The final certificates need no assumption about the search. [tail_colors.py](tail_colors.py) implements the approach for 4,096. A separate JavaScript search with randomized reassignments found the larger certificate.

| Order | Eligible elements | Classes | Within-class pairs checked | Exact maximum |
|---:|---:|---:|---:|---:|
| [4,096](colors4096.md) | 6,118 | 2,048 | 6,963 | 2,048 |
| [8,192](colors8192.md) | 12,830 | 4,096 | 15,241 | 4,096 |

[verify_colors.py](verify_colors.py) recomputes the semigroup through $kL$ by $k$ rounds of unrestricted addition of one generator. It checks coverage without repetition of every integer below $kL/2$ whose diagonal is allowed. The binary representation of any residue $i<L$ gives $kL+i$ as a sum of $k$ generators by padding with $L$. Thus all integers at least $kL$ belong to the semigroup, excluding all larger vertices. The verifier checks the forbidden sum for every distinct pair in each class. The lower bound comes from $[0,L/2)$.

The triangle argument in [forbidden sums](forbidden-sums.md) rules out continuing this certification strategy to arbitrarily large orders with any fixed constant times $L$ classes. No extrapolation from this table is justified.
