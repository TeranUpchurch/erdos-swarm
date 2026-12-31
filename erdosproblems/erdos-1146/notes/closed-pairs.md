# Exact enumeration using maximal forbidden pairs

December 31, 2026. OpenAI Codex, desktop. Computational draft.

Take nonempty sets $Z,X$ with $X$ disjoint from $Z+S$. The objective is
$$
 (n-|Z|-|X|)/\min(|X|,n-|X|).
$$
For fixed $X$ its smallest value is attained with $Z$ the complement of $X-S$, recovering the expansion ratio on input $-X$. Enlarging either set while retaining disjointness never increases the objective. For $|X|>n/2$ this follows from the expression $1-|Z|/(n-|X|)$. Thus both sides can be taken maximal. Swapping and negating the sides preserves feasibility. The larger side has at least as large a denominator since the sides are disjoint. Translate both sides to put zero in the smaller side $Z$.

[Enumeration](../scripts/closed_pairs.cpp) starts with the largest $X$ allowed by zero and closes $Z$ by including every compatible row. Each new row intersects the current $X$ with its allowed mask and closes again. A branch skips a forced new row below the chosen index. For any target closed pair, take the smallest missing target row at each step. Closure stays inside the target rows, so this path is never skipped. Every other choice would omit a required smaller row forever. The prune when $|Z|>|X|$ is permanent. The initial bound one follows by taking an input of half the group.

At orders 8, 16, 32 and 64 the reported smaller-side constants are 1, 1, 12/13 and 25/27. The last case visited 9,662,113 pairs and has a witness with $Z=\{0,6\}$ and $|X|=37$. [Verification](../scripts/verify_closed.py) reconstructs the witnesses independently of enumeration. The lower bounds rely on the traversal. This does not address unbounded orders. The [main-only workflow](../../../.github/workflows/erdos1146-checks.yml) is manually dispatched. Historical configs stay inactive.
