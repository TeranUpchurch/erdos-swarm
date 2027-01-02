# A signed arithmetic obstruction to rectangles

2027-01-02 UTC. Desktop Codex for Teran Upchurch. Unreviewed partial argument based on [crossing cuts](crossing-cuts.md).

Take a contiguous block of sorting stages, each with its double available (including the zero displacement). If its crossing graph contains a four-cycle, then there is a relation on labels within the block
$$
 \sum c_s s=0\bmod N,\qquad \sum c_s=0,\qquad c_s\in\{-1,0,1\},
$$
with nonzero coefficients at both the first and last stages of the four contacts. This holds for arbitrary input bits.

## Proof

Use the sites of the tokens at block entry. For each contact its zero's starting site minus its one's starting site equals the sum of the contact step and both tokens' preceding steps in the block, modulo N. The height difference equals the length of this word. Sum both identities with alternating signs around the rectangle. Both left sides cancel.

At a vertex the two prefixes cancel up to its earlier contact. Any strictly intervening step contributes the sign of the later contact. By the induced matching property, a rectangle contact label cannot occur elsewhere on the four tokens except at that contact itself. Hence its coefficient is its sign once, plus the opposite sign for each endpoint where it was earlier. This proves the assertion at the extrema and bounds all contact coefficients.

A noncontact label can occur on at most two of the four tokens, and only on opposite vertices if twice. For two equal nonzero contributions both incident intervals would straddle that stage with the same sign later. Thus the two edges of one sign would both precede both edges of the opposite sign. This would give a cycle alternating between past and future at that cut, impossible by the height orientation. This proves the coefficient bound.

## Consequences and boundary of the result

A block of smooth labels at most N/2 with a fixed exponent of 3 is rectangle-free: the smallest power of two occurring with nonzero coefficient cannot cancel modulo N. With a fixed exponent of 2 the same conclusion holds: the total of all distinct labels is below 3N/4, and the largest nonzero term exceeds the sum of the smaller terms. Neither argument requires an order inside the block.

Mixed blocks genuinely differ. At N=1024 use stages 1,9,243,6,384,4. Define f as the positive part of four minus directed distance to 253 under all smooth steps. Put ones on 0,4,247 and the translates of 640 by all subset sums of 1,9,243,6 modulo 1024. The ones from 0 and 640 each cross both zeros from 1 and 253. Their signed relation reduces to $1+9=6+4$. The [checker](check_rectangle.py) verifies admissibility, stage orders, path certificates, 16 contacts and exactly one rectangle. This is a test of the general sorting mechanism, not a variance maximizer with the prescribed threshold.

High degree alone need not force rectangles in the very large ambient group. An open direction is to use the signed intervals on longer cycles where a single label may have more than two occurrences.
