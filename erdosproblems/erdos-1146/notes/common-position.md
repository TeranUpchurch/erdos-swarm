# A common position for almost all available shifts

Research draft for Teran Upchurch with OpenAI Codex. This uses the reverse assignment of [sharp-prefix.md](sharp-prefix.md). The result concerns actual words with the remaining positions fixed. As in [connected-words.md](connected-words.md), starting points can vary.

For $v\in L_j$ let $I(v)$ consist of all labels occurring in some shortest word from $X$. Give each label an arbitrary fixed positive weight $w_s$, and let $W_v=\sum_{s\in I(v)}w_s$. Write $e\prec v$ if $e\in E$ and $v-e\in(j-1)S$. For every such $e$, $I(e)\subseteq I(v)$. More precisely, fix any length-$(j-1)$ suffix summing to $v-e$. It can follow **every** initial letter in $I(e)$, since $e-s\in X$ for all those letters.

There is a probability kernel $P(v,e)$ supported on $e\prec v$ such that
$$
 \sum_{v\in L_j} P(v,e)\frac{W_v}{W_e}\le c^{j-1}\qquad(e\in E).
 \tag{1}
$$
In particular
$$
 \frac1M\sum_{v\in L_j}\left(\frac{W_v}{\max_{e\prec v} W_e}-1\right)
 \le c^{j-1}\epsilon-\ell_j .
 \tag{2}
$$
For $j\mu=o(1)$ and any $\eta>0$, all but an $O(j^2\mu\epsilon/\eta)$ fraction of endpoints have a fixed suffix allowing at least $(1-\eta)W_v$ of the available first-letter weight. The estimate is uniform in the weights but the chosen suffix and exceptional set may depend on them.

## Proof by routing a distinguished letter

For each $s$ separately put $s$ first in the priority at the root. From each $v$ with $s\in I(v)$ the chosen word then starts with $s$. Iterate the prefix routing to depth one, obtaining a probability kernel $P_s$ on this domain with column sums at most $c^{j-1}$. This holds because each routing matrix has column sums at most $c$. All paths retain the initial letter and hence end at $e$ with $s\in I(e)$. Each step is removed by a genuine shift, so $e\prec v$.

Average these kernels at $v$ with probabilities $w_s/W_v$ on $I(v)$. After multiplying the resulting row by $W_v$, the total received at $e$ is at most $c^{j-1}\sum_{s\in I(e)}w_s$. This proves (1). Summing it over $e$ proves (2) since the minimum ratio at each $v$ is no larger than the average. Apply the sharp prefix estimate and Markov's inequality.

## A common suffix avoiding a small exceptional set

For any $B\subseteq E$, (1) gives $\sum_v P(v,B)\le c^{j-1}|B|$ since all ratios are at least one. Thus endpoints for which no witness outside $B$ retains the prescribed weight fraction have relative frequency at most
$$
 c^{j-1}|B|/|L_j| + O(j^2\mu\epsilon/\eta).
$$
Indeed choose a uniform endpoint and sample from the kernel. The chance of landing in $B$ is bounded by the first term and the chance of excessive loss by the second. In particular the witness can also satisfy a typical boundary property such as the incoming degree estimate of [transport.md](transport.md).

## A limit on what the suffix can contain

If $2t\in S$ then a suffix using $t$ cannot allow $t$ as first letter, since this would shorten the word. More generally each suffix letter $t$ excludes every initial letter $s$ with $t+s\in S$. In unweighted terms the union of all those exclusions within $I(v)$ must be small for a good suffix. The smooth shifts have many pairs whose sum is not smooth, so this does not yet force a contradiction.
