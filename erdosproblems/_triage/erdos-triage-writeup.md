# Erdős open problems: full triage for a first full proof

*Written 2026-12-29. Covers every problem that `research/erdos-open.md` lists as still open (383 problems). The goal is a problem whose **main question** we could fully prove first, so we can make the public claim and submit it.*

**How to read this**
- Each row says what the main question asks and why a full proof is out of reach here, in the same style as the 700s triage.
- **⟲** means we or the local swarm have worked on it before.
- "Forum claims" counts the proof-claim posts on its erdosproblems.com forum thread.
- **Left out:** the 259 problems in *Claimed in Ledger* (72), *Lean recorded* (93) and *Other disagreement* (94), plus the 579 marked *Resolved*. Each of those already has a claimed or recorded proof, so a first proof isn't available.
- **Background:** erdosproblems.com now treats abc, RH, GRH, Schanuel's conjecture and weak Bombieri–Lang as resolved (all December 2026). I checked every problem whose notes cite one of these. The results are in the promising section.

## Bottom line

Almost every main question still open has held out through a year of heavy AI attacks. The ones that look doable are crowded: #203, #273, #647, #850, #938, #1056 and #366 each have several to dozens of public projects. The quiet ones are deep (prime patterns, Ramsey growth, irrationality, set theory). Nothing on the list is both quiet and realistically provable. The few with a real chance are below.

## Promising problems

### Tier 1: best shots at a first full proof

| Problem | Why it's on this list | What a full proof needs | Odds |
|---|---|---|---|
| [#835](https://www.erdosproblems.com/835) ⟲ χ(J(2k,k)) > k+1 for all k > 2 | Only the prime k+1 case is left. Our local-obstruction approach is unusual, and settling k = 16 by computer would be a citable first. 3 CI runs are going on `<separate-compute-repo>`. | An argument that the area within two swaps of one set can never be coloured, for every prime k+1. The computer only covers single k. | Low–medium; we have the most context here |
| [#938](https://www.erdosproblems.com/938) Finitely many 3-term APs of *consecutive* powerful numbers? | Search data points to **no**: 521 such triples below 10^23 (Iulian Robert Andrei, Dec 2026), sorting into 24 families. A disproof would settle the main question. | An infinite family of APs where we can also prove no powerful number sits between the terms. seryn33 proved one Pell family is never consecutive, so the second condition is the real obstacle. | Low; 4 repos active |

### Tier 2: one computer find would settle it (search-friendly, low odds)

| Problem | What one find would do | Searched so far |
|---|---|---|
| [#647](https://www.erdosproblems.com/647) ($44) | One n > 24 with max_{m<n}(m+τ(m)) ≤ n+2 answers it yes | To 10^12; 27 repos; Erdős thought it "extremely doubtful" |
| [#366](https://www.erdosproblems.com/366) | One 2-full n with n+1 3-full answers it | To 10^31. abc now gives finiteness, and a project claims none exist |
| [#470](https://www.erdosproblems.com/470) ($10) | One odd weird number | To about 10^21 |
| [#7](https://www.erdosproblems.com/7), [#273](https://www.erdosproblems.com/273), [#203](https://www.erdosproblems.com/203) | One covering system settles each | Crowded (#273 has about 20 repos; a Lean-checked bound says any system has lcm ≥ 2.2×10^7) |
| [#1142](https://www.erdosproblems.com/1142) | One n > 105 answers only the "any n" part, not "infinitely many" | Classical searches far beyond 2^40; only 2 repos |

### Tier 3: newly unconditional? Checked; none is finished

| Problem | Conditional result | What the resolution actually gives |
|---|---|---|
| [#445](https://www.erdosproblems.com/445) ⟲ | Foo's MathOverflow argument + GRH | GRH makes Linnik's exponent 2+o(1), which gives inverse pairs below p^{3/4+o(1)} near 0 only. The question needs every interval and every c > 1/2 |
| [#208](https://www.erdosproblems.com/208) ⟲ | Granville, assuming abc | Part 1 is now proven; part 2 is still open |
| [#291](https://www.erdosproblems.com/291) | Wu–Yan, assuming Schanuel | One density statement; the main question is still open |
| [#325](https://www.erdosproblems.com/325) ⟲ | Hypothesis K* (weak Bombieri–Lang) | Only the x^{3/k−o(1)} version; the strong form is still open |
| [#366](https://www.erdosproblems.com/366), [#850](https://www.erdosproblems.com/850) | abc (#850: Shorey–Tijdeman with Baker's explicit form) | Finiteness only. "Are there any" needs a usable explicit constant. The one stated publicly (Alpöge, Dec 2026) is a tower of exponentials, far too big to search |
| [#233](https://www.erdosproblems.com/233), [#969](https://www.erdosproblems.com/969) ⟲ | RH | RH gives weaker exponents than the conjecture |
| #15, #218, #428, #855 and others | Prime k-tuples / Hypothesis H | Those conjectures are still open |

Others are harvesting abc consequences fast. Within a day of OpenAI's abc release, one Zenodo author posted Lean proofs of #935, #367, #137, #977 and #373, and those problems are no longer open targets.

### Tier 4: sub-questions (not the main problem, but listed as separate open statements)
- **#931 `exists_prime`:** for two blocks of consecutive integers with the same prime factors, must a prime lie between them? The counterexample search was started (to 3×10^6) and is not finished.
- **#1186 `prs_conjecture`:** δ₃ = 117/2192 (Graham's $100 question).

**Recommendation:** go back to #835, where we have an actual edge. Read the three CI runs as they finish. A k = 10 radius-2 UNSAT means the local method scales, and k = 16 becomes the target.

# All open problems

## Open match (190 problems: every tracker agrees it is open)

| Problem | What it asks | Why it's out of reach |
|---|---|---|
| [#5](https://www.erdosproblems.com/5) | Which limits of (prime gap)/log n occur? | Prime-gap distribution; needs new ideas beyond Maynard-type results |
| [#7](https://www.erdosproblems.com/7) | Covering system with all moduli odd ($25) | Famous; Balister et al. results suggest no, but open; crowded |
| [#9](https://www.erdosproblems.com/9) ⟲ | Do odd numbers not of the form p+2^k+2^l have positive upper density? | Needs covering-system plus sieve ideas; open since 1950s |
| [#11](https://www.erdosproblems.com/11) | Is every large odd n a squarefree number plus a power of 2? | Verified far; a proof needs sieve breakthroughs |
| [#15](https://www.erdosproblems.com/15) ⟲ | Does Σ(−1)^n n/p_n converge? | Only known conditionally on strong prime-tuples conjectures (Tao) |
| [#17](https://www.erdosproblems.com/17) ⟲ | Infinitely many primes p with all even n ≤ p−3 a difference of primes ≤ p? | Prime-pattern question; hopeless with current methods |
| [#19](https://www.erdosproblems.com/19) | Erdős–Faber–Lovász ($500) | Proved for large n (Kang et al.); small n needs a different proof; famous |
| [#23](https://www.erdosproblems.com/23) | Triangle-free on 5n vertices: bipartite after deleting ≤ n² edges? | Famous; best is 1.064n² |
| [#25](https://www.erdosproblems.com/25) | Does the set avoiding a residue system always have log density? | Deep sieve/structure question |
| [#28](https://www.erdosproblems.com/28) | Erdős–Turán for bases: limsup r(n) = ∞ ($500) | Famous |
| [#32](https://www.erdosproblems.com/32) | Thin additive complement of primes, o((log N)²)? | Open; partial results only |
| [#33](https://www.erdosproblems.com/33) | Smallest additive complement of the squares | Estimate-type; open |
| [#40](https://www.erdosproblems.com/40) | Density threshold for the Erdős–Turán conjecture ($500) | Stronger than #28 |
| [#41](https://www.erdosproblems.com/41) | B_3-type sets: liminf ∣A∩[1,N]∣/N^{1/3} = 0? ($500) | Famous Sidon-type |
| [#44](https://www.erdosproblems.com/44) | Can every finite Sidon set be extended to near-optimal size? | Open; constructions resist |
| [#62](https://www.erdosproblems.com/62) ⟲ | Common 4-chromatic subgraph of two ℵ₁-chromatic graphs | Infinite combinatorics; open |
| [#68](https://www.erdosproblems.com/68) ⟲ | Is Σ 1/(n!−1) irrational? | Irrationality; no method known |
| [#70](https://www.erdosproblems.com/70) ⟲ | Partition relation c → (β, n)^3_2 | Set theory; open |
| [#78](https://www.erdosproblems.com/78) | Constructive exponential Ramsey lower bound ($100) | Famous |
| [#85](https://www.erdosproblems.com/85) ⟲ | Is f(n) (min degree forcing C4) eventually monotone? | Tied to C4 Turán structure; open |
| [#91](https://www.erdosproblems.com/91) | Distinct-distance minimisers: at least two non-similar? | Geometry; open |
| [#103](https://www.erdosproblems.com/103) ⟲ | Number of diameter-minimising unit-separated configurations → ∞? | Geometry; open |
| [#107](https://www.erdosproblems.com/107) | Happy ending f(n) = 2^{n−2}+1 ($500) | Famous; Suk's n^{O(1)}2^n bound |
| [#112](https://www.erdosproblems.com/112) ⟲ | Directed Ramsey numbers k(n,m) | Determine-type |
| [#120](https://www.erdosproblems.com/120) | Erdős similarity conjecture ($100) | Famous; special cases only |
| [#141](https://www.erdosproblems.com/141) | k consecutive primes in arithmetic progression | Beyond reach for k ≥ 11 (and as k→∞) |
| [#142](https://www.erdosproblems.com/142) | Asymptotic for r_k(N) ($10000) | Famous |
| [#149](https://www.erdosproblems.com/149) | Strong chromatic index ≤ (5/4)Δ² | Famous; best 1.772Δ² |
| [#155](https://www.erdosproblems.com/155) ⟲ | F(N+k) ≤ F(N)+1 for Sidon maxima | Needs exact Sidon structure; open |
| [#158](https://www.erdosproblems.com/158) ⟲ | B_2[2] sets: liminf density/x^{1/2} = 0? | Project claims constructions |
| [#159](https://www.erdosproblems.com/159) | R(C4,K_n) ≪ n^{2−c} ($100) | Famous Ramsey |
| [#162](https://www.erdosproblems.com/162) | Quasi-random colourings F(n,α) | Estimate-type |
| [#165](https://www.erdosproblems.com/165) | Asymptotic formula for R(3,k) ($250) | Famous |
| [#167](https://www.erdosproblems.com/167) ⟲ | Tuza's conjecture | Famous |
| [#169](https://www.erdosproblems.com/169) | Max Σ1/n over k-AP-free sets vs log W(k) | Tied to van der Waerden growth |
| [#188](https://www.erdosproblems.com/188) | Unit-distance red / blue unit-AP colouring: smallest k | Bounds 6 ≤ k ≤ 10^7 |
| [#195](https://www.erdosproblems.com/195) ⟲ | Monotone APs in permutations of ℤ | Worked here before; ℤ case still open |
| [#200](https://www.erdosproblems.com/200) ⟲ | Longest AP of primes ≤ N is o(log N)? | Prime-pattern; hard |
| [#201](https://www.erdosproblems.com/201) ⟲ | G_k(N): AP-free subsets of arbitrary N-sets | Determine-type; small cases only |
| [#203](https://www.erdosproblems.com/203) ⟲ | Is some 2^k3^l m+1 always composite? | Covering construction; 4+ groups, mostly negative results |
| [#233](https://www.erdosproblems.com/233) | Σ d_n² ≪ N(log N)² | Even RH (now proved) only gives (log N)³ |
| [#234](https://www.erdosproblems.com/234) ⟲ | Density of normalised prime gaps is continuous | Prime-gap distribution; hard |
| [#236](https://www.erdosproblems.com/236) | Representations n = p+2^k are o(log n)? | Open |
| [#238](https://www.erdosproblems.com/238) | Many consecutive primes with pairwise large gaps | Prime-gap; partial |
| [#241](https://www.erdosproblems.com/241) | B_3 sets: f(N) ~ N^{1/3}? ($100) | Famous Sidon-type |
| [#243](https://www.erdosproblems.com/243) | Sylvester-sequence rigidity | Irrationality-type; open |
| [#244](https://www.erdosproblems.com/244) ⟲ | Density of p+⌊C^k⌋ positive? | Open beyond integer C |
| [#247](https://www.erdosproblems.com/247) ⟲ | Σ 2^{−a_n} transcendental for sparse a_n? | Transcendence; hard |
| [#249](https://www.erdosproblems.com/249) | Is Σ φ(n)/2^n irrational? | Irrationality; no method |
| [#257](https://www.erdosproblems.com/257) | Σ_{n∈A} 1/(2^n−1) irrational for every infinite A? | Irrationality; open |
| [#271](https://www.erdosproblems.com/271) | Explicit Stanley sequences A(n)? | Open |
| [#276](https://www.erdosproblems.com/276) | Composite Lucas sequence with no covering responsible | Conjecturally solved (Ismailescu–Son); proof gap is hard |
| [#282](https://www.erdosproblems.com/282) | Greedy Egyptian fractions over A terminate? | Open |
| [#287](https://www.erdosproblems.com/287) | Egyptian 1 = Σ1/n_i forces a gap ≥ 3 | Checked to 10^3451; needs prime-pair conjecture |
| [#288](https://www.erdosproblems.com/288) | Finitely many interval pairs with integer reciprocal sum | Open even for ∣I_2∣ = 1 |
| [#307](https://www.erdosproblems.com/307) | (Σ_P 1/p)(Σ_Q 1/q) = 1 for prime sets | Needs ∣P∪Q∣ ≥ 60; witness search unpromising |
| [#312](https://www.erdosproblems.com/312) | Subset sums of reciprocals close to 1: ε(K) | Paper claims exp(−c√(K log K)) |
| [#317](https://www.erdosproblems.com/317) | Signed harmonic sums within c/2^n of 0 | Open |
| [#322](https://www.erdosproblems.com/322) ⟲ | Representations as sums of k k-th powers | Hypothesis K* claimed via weak Bombieri–Lang |
| [#325](https://www.erdosproblems.com/325) ⟲ | Sums of three k-th powers count ≫ x^{3/k} | ε-version now follows from K* (site notes it) |
| [#340](https://www.erdosproblems.com/340) ⟲ | Growth of the greedy Sidon sequence | Long shot |
| [#375](https://www.erdosproblems.com/375) | Grimm's conjecture | Implies Legendre-strength gap bounds |
| [#376](https://www.erdosproblems.com/376) | C(2n,n) coprime to 105 infinitely often | Famous digit problem |
| [#377](https://www.erdosproblems.com/377) ⟲ | Σ_{p∤C(2n,n)} 1/p bounded? | Open |
| [#388](https://www.erdosproblems.com/388) | Equal products of consecutive integers: classify | Open; related to #931 |
| [#404](https://www.erdosproblems.com/404) | p-adic valuation of sums of distinct factorials | Project claims bounds |
| [#406](https://www.erdosproblems.com/406) | Powers of 2 with base-3 digits in {0,1}: finitely many? | Digit problem; hard |
| [#410](https://www.erdosproblems.com/410) ⟲ | σ iterates grow super-exponentially? | Open |
| [#412](https://www.erdosproblems.com/412) ⟲ | Do σ-iterate orbits of any two n meet? | Open |
| [#414](https://www.erdosproblems.com/414) ⟲ | Do n+τ(n) orbits always merge? | Open |
| [#422](https://www.erdosproblems.com/422) ⟲ | Hofstadter-type recurrence misses infinitely many? | Notoriously opaque |
| [#423](https://www.erdosproblems.com/423) | Sums of consecutive earlier terms sequence growth | Project claims bounds |
| [#428](https://www.erdosproblems.com/428) | Positive relative density A with n−a all prime | Needs prime tuples even for limsup |
| [#430](https://www.erdosproblems.com/430) ⟲ | Greedy sequence with large prime factors | Prime-gap type |
| [#445](https://www.erdosproblems.com/445) ⟲ | Inverse pairs ab ≡ 1 in intervals of length p^c, c > 1/2 | Site says GRH (now proved) + an MO argument gives it; no full write-up yet |
| [#454](https://www.erdosproblems.com/454) ⟲ | limsup (min_i p_{n+i}+p_{n−i} − 2p_n) = ∞ | Prime-pattern |
| [#458](https://www.erdosproblems.com/458) | lcm(1..p_{k+1}−1) < p_k lcm(1..p_k) | Counterexample needs 3 prime powers in one prime gap; proof needs Legendre-strength input |
| [#460](https://www.erdosproblems.com/460) | Coprime-shift greedy sequence: Σ1/a_i → ∞ | Open |
| [#461](https://www.erdosproblems.com/461) | Distinct smooth parts in short intervals | Open |
| [#463](https://www.erdosproblems.com/463) ⟲ | Composite m with n+f(n) < m < n+p(m) | Prime-gap type |
| [#472](https://www.erdosproblems.com/472) ⟲ | Prime sequence q_{n+1} = q_n + q_i − 1 infinite? | Open |
| [#479](https://www.erdosproblems.com/479) | 2^n ≡ k (mod n) infinitely often for every k ≠ 1 | Known for special k; general case open |
| [#495](https://www.erdosproblems.com/495) ⟲ | Littlewood conjecture | Famous |
| [#500](https://www.erdosproblems.com/500) | Turán density of K_4^(3) ($500) | Famous |
| [#528](https://www.erdosproblems.com/528) ⟲ | Self-avoiding walk connective constant | Famous probability |
| [#529](https://www.erdosproblems.com/529) ⟲ | Self-avoiding walk displacement | Famous probability |
| [#531](https://www.erdosproblems.com/531) ⟲ | Folkman-type subset-sum Ramsey F(k) | Estimate-type |
| [#539](https://www.erdosproblems.com/539) | ∣{a/(a,b)}∣ ≥ h(n) | Paper claims n^{1/2+o(1)} |
| [#554](https://www.erdosproblems.com/554) | Multicolour odd cycles vs triangles | Ramsey; open |
| [#558](https://www.erdosproblems.com/558) ⟲ | Multicolour R_k(K_{s,t}) | Determine-type |
| [#560](https://www.erdosproblems.com/560) ⟲ | Size Ramsey numbers of K_{n,n} | Determine-type |
| [#563](https://www.erdosproblems.com/563) ⟲ | Quasi-random colourings F(n,α) | Estimate-type |
| [#568](https://www.erdosproblems.com/568) ⟲ | Linear Ramsey goodness | Ramsey; open |
| [#572](https://www.erdosproblems.com/572) | ex(n; C_{2k}) ≫ n^{1+1/k} | Famous extremal |
| [#576](https://www.erdosproblems.com/576) ⟲ | Turán number of the hypercube Q_k | Famous extremal |
| [#583](https://www.erdosproblems.com/583) | Erdős–Gallai path decomposition | Famous |
| [#584](https://www.erdosproblems.com/584) | Short-cycle-connected dense subgraphs | Open |
| [#589](https://www.erdosproblems.com/589) ⟲ | No-4-on-a-line to no-3-on-a-line g(n) | Estimate-type |
| [#596](https://www.erdosproblems.com/596) ⟲ | Ramsey properties of G1-free graphs | Classification; open |
| [#614](https://www.erdosproblems.com/614) ⟲ | f(n,k) degree-forcing | Determine-type |
| [#627](https://www.erdosproblems.com/627) ⟲ | Does max χ/ω over n-vertex graphs, scaled by n/(log n)², have a limit? | Random-graph asymptotics; open |
| [#628](https://www.erdosproblems.com/628) | Erdős–Lovász Tihany conjecture | Famous; only small cases known |
| [#629](https://www.erdosproblems.com/629) | Smallest bipartite graph with list chromatic number k | Estimate-type |
| [#647](https://www.erdosproblems.com/647) | Is there n > 24 with max_{m<n}(m+τ(m)) ≤ n+2? ($44) | Searched to 10^12; 27 GitHub repos; Erdős doubted any exist |
| [#660](https://www.erdosproblems.com/660) | Convex polyhedron in ℝ³: (1−o(1))n/2 distinct distances? | Geometry; open |
| [#661](https://www.erdosproblems.com/661) | Bipartite distinct distances o(n/√log n)? ($50) | Project claims a disproof |
| [#663](https://www.erdosproblems.com/663) ⟲ | Least prime not dividing a k-block < (1+o(1)) log n | Sieve; hard |
| [#665](https://www.erdosproblems.com/665) ⟲ | Pairwise balanced designs with few block sizes | Design theory; open |
| [#667](https://www.erdosproblems.com/667) ⟲ | H(n;p,q) clique growth | Estimate-type |
| [#677](https://www.erdosproblems.com/677) | Is lcm(n+1..n+k) never repeated? | Erdős–Woods flavour; hard |
| [#681](https://www.erdosproblems.com/681) | Composite n+k with p(n+k) > k² | Hard |
| [#683](https://www.erdosproblems.com/683) | Largest prime factor of C(n,k) ≥ min(n−k+1, k^{1+c}) | Sylvester–Schur strengthening; hard |
| [#691](https://www.erdosproblems.com/691) | Density-1 sets of multiples: characterise | Classification; open |
| [#693](https://www.erdosproblems.com/693) ⟲ | Gaps between integers with a divisor in (n,2n) | Estimate-type |
| [#695](https://www.erdosproblems.com/695) ⟲ | Prime chains p_{i+1} ≡ 1 (mod p_i): growth | Needs Linnik-type advances |
| [#712](https://www.erdosproblems.com/712) | Hypergraph Turán densities ($500) | Famous |
| [#714](https://www.erdosproblems.com/714) ⟲ | ex(n; K_{r,r}) ≫ n^{2−1/r} | Famous extremal |
| [#723](https://www.erdosproblems.com/723) | Projective planes only of prime-power order | Famous |
| [#724](https://www.erdosproblems.com/724) ⟲ | MOLS f(n) ≫ n^{1/2} | Famous |
| [#734](https://www.erdosproblems.com/734) | PBDs with O(√n) blocks of each size | Design theory; open |
| [#743](https://www.erdosproblems.com/743) | Gyárfás tree packing conjecture | Famous; large-n results only |
| [#749](https://www.erdosproblems.com/749) | Thin bases with dense A+A | Upper-density variant claimed |
| [#779](https://www.erdosproblems.com/779) | Primorial plus a prime is prime | Prime-pattern; hopeless |
| [#787](https://www.erdosproblems.com/787) | Sum-avoiding subsets g(n) | Paper claims bound |
| [#810](https://www.erdosproblems.com/810) ⟲ | Rainbow-cycle-free colourings with εn² edges | Worked here before |
| [#826](https://www.erdosproblems.com/826) | τ(n+k) ≪ k for all k, infinitely often | Sieve; hard |
| [#827](https://www.erdosproblems.com/827) | Distinct circumradii subsets n_k | Estimate-type |
| [#828](https://www.erdosproblems.com/828) | φ(n) ∣ n+a infinitely often for every a | Lehmer-type; hard |
| [#829](https://www.erdosproblems.com/829) | Sums of two cubes r(n) ≪ (log n)^{O(1)} | Hard |
| [#831](https://www.erdosproblems.com/831) | Distinct circle radii h(n) | Estimate-type |
| [#835](https://www.erdosproblems.com/835) ⟲ | χ(J(2k,k)) > k+1 for all k > 2 | Ours: composite k+1 done by others; prime case open; CI running |
| [#849](https://www.erdosproblems.com/849) ⟲ | Every multiplicity t occurs for C(n,k) = a | Singmaster-type; hard |
| [#850](https://www.erdosproblems.com/850) | Erdős–Woods: x,y with equal radicals at x, x+1, x+2 | Strong explicit abc needed; 14 repos; claimed abc constant is tower-sized |
| [#855](https://www.erdosproblems.com/855) | π(x+y) ≤ π(x)+π(y) | Believed false (conflicts with prime k-tuples) |
| [#864](https://www.erdosproblems.com/864) | Near-Sidon sets size | Estimate-type |
| [#879](https://www.erdosproblems.com/879) | Max sum of coprime sets G(n) vs H(n) | Open |
| [#889](https://www.erdosproblems.com/889) | New prime factors in shifted blocks | Hard |
| [#891](https://www.erdosproblems.com/891) | Integers with > k prime factors in [n, n+p_1…p_k) | Hard |
| [#893](https://www.erdosproblems.com/893) ⟲ | Σ τ(2^k−1): does f(2n)/f(n) converge? | Hard |
| [#901](https://www.erdosproblems.com/901) ⟲ | Property B m(n) | Worked here before; m(5) open |
| [#902](https://www.erdosproblems.com/902) | Dominating tournaments f(n) | Estimate-type |
| [#912](https://www.erdosproblems.com/912) | Distinct exponents in n!: h(n) ~ c√(n/log n) | Hard |
| [#913](https://www.erdosproblems.com/913) | n(n+1) with all exponents distinct, infinitely often | Hard |
| [#930](https://www.erdosproblems.com/930) ⟲ | Products of r long disjoint blocks never a perfect power | Hard (Erdős–Selfridge extension) |
| [#932](https://www.erdosproblems.com/932) | Two smooth integers inside infinitely many prime gaps | Prime-gap; hard |
| [#933](https://www.erdosproblems.com/933) | limsup 2^k3^l/(n log n) = ∞ for n(n+1) | abc points the other way; hard |
| [#938](https://www.erdosproblems.com/938) | Finitely many 3-term APs of consecutive powerful numbers? | 521 triples to 10^23 suggest 'no', but proving consecutiveness of an infinite family is hard; active |
| [#939](https://www.erdosproblems.com/939) | Sums of r−2 coprime r-powerful numbers r-powerful | Partial constructions; abc-type |
| [#942](https://www.erdosproblems.com/942) | Powerful numbers between consecutive squares | Hard |
| [#945](https://www.erdosproblems.com/945) | Runs with distinct τ values F(x) | Hard |
| [#951](https://www.erdosproblems.com/951) | Beurling-type sequences with separated products | Open; analytic |
| [#954](https://www.erdosproblems.com/954) | Greedy additive sequence counting | Open |
| [#955](https://www.erdosproblems.com/955) | s^{-1} of density-0 sets has density 0 | Partial results (Pollack et al.); hard |
| [#961](https://www.erdosproblems.com/961) ⟲ | Blocks with a prime factor > k: f(k) | Estimate-type; worked here before |
| [#962](https://www.erdosproblems.com/962) | k(n) for blocks with large prime factors | Papers claim bounds |
| [#969](https://www.erdosproblems.com/969) ⟲ | Order of the squarefree error term | RH gives x^{17/54+ε}; target needs more |
| [#972](https://www.erdosproblems.com/972) | Primes p with ⌊pα⌋ prime | Hard |
| [#975](https://www.erdosproblems.com/975) | Σ τ(f(n)) ~ cX log X for irreducible f | Known for deg ≤ 2; hard |
| [#979](https://www.erdosproblems.com/979) | Sums of k k-th powers of primes: limsup f_k = ∞ | Hard |
| [#1003](https://www.erdosproblems.com/1003) | φ(n) = φ(n+1) infinitely often | Hard |
| [#1004](https://www.erdosproblems.com/1004) | Distinct φ over (log x)^c-blocks | Hard |
| [#1011](https://www.erdosproblems.com/1011) | f_r(n) triangle-forcing edges | Project claims f_6 |
| [#1029](https://www.erdosproblems.com/1029) | R(k)/(k2^{k/2}) → ∞ ($100) | Famous Ramsey |
| [#1030](https://www.erdosproblems.com/1030) | R(k+1,k) > (1+c)R(k,k) | Famous Ramsey |
| [#1049](https://www.erdosproblems.com/1049) | Σ 1/(t^n−1) irrational for rational t > 1 | Known near integers; t = 3/2 needs new idea; 2 groups active |
| [#1053](https://www.erdosproblems.com/1053) ⟲ | k-perfect: k = o(log log n)? | Worked here before |
| [#1055](https://www.erdosproblems.com/1055) ⟲ | Prime classes via p+1 factorisation | Worked here before |
| [#1056](https://www.erdosproblems.com/1056) | k consecutive intervals with products ≡ 1 mod p | Equivalent to Noll–Simmons equal factorials; 9 repos |
| [#1073](https://www.erdosproblems.com/1073) ⟲ | Composite u ∣ n!+1 count | Worked here before |
| [#1086](https://www.erdosproblems.com/1086) ⟲ | Equal-area triangles g(n) | Estimate-type; worked here |
| [#1094](https://www.erdosproblems.com/1094) ⟲ | Least prime factor of C(n,k) ≤ max(n/k,k) | Worked here before |
| [#1107](https://www.erdosproblems.com/1107) ⟲ | r+1 r-powerful numbers suffice | Worked here before |
| [#1109](https://www.erdosproblems.com/1109) | Squarefree sumset sets f(N) | Hard |
| [#1113](https://www.erdosproblems.com/1113) ⟲ | Sierpinski numbers without covering sets | Worked here before |
| [#1135](https://www.erdosproblems.com/1135) | Collatz ($500) | Famous |
| [#1137](https://www.erdosproblems.com/1137) | Products of consecutive prime gaps vs max gap² | Beyond current methods |
| [#1142](https://www.erdosproblems.com/1142) | n − 2^k prime for all 2^k < n: any n > 105? | Prime-pattern; only searchable |
| [#1146](https://www.erdosproblems.com/1146) | Is {2^m3^n} an essential component? | Open; 2 repos |
| [#1157](https://www.erdosproblems.com/1157) ⟲ | Hypergraph Turán for (k,s) families | Worked here before |
| [#1158](https://www.erdosproblems.com/1158) ⟲ | ex_t(n, K_t(r)) lower bound | Worked here before |
| [#1159](https://www.erdosproblems.com/1159) ⟲ | Projective-plane blocking sets with bounded line intersections | Worked here before |
| [#1175](https://www.erdosproblems.com/1175) ⟲ | Triangle-free subgraphs of large chromatic number | Worked here before |
| [#1178](https://www.erdosproblems.com/1178) ⟲ | d_r(e) for o(n²) Turán | Worked here before |
| [#1181](https://www.erdosproblems.com/1181) ⟲ | q(n, log n) < (1−c)(log n)² | Worked here before |
| [#1192](https://www.erdosproblems.com/1192) ⟲ | Thin bases of order r | Worked here before |
| [#1194](https://www.erdosproblems.com/1194) | Unique-difference sets: growth of a_n | GPT-5.4 argument gives n^{2−o(1)} i.o. |
| [#1200](https://www.erdosproblems.com/1200) ⟲ | Covering with Σ1/p bounded | Worked here before |
| [#1203](https://www.erdosproblems.com/1203) ⟲ | F(n) → ∞ for ω(n+k) | Worked here before |
| [#1208](https://www.erdosproblems.com/1208) | Distinct-distance subsets F_d(n) | Recent bounds (Lee–Pohoata–Zhu) |
| [#1210](https://www.erdosproblems.com/1210) | Σ 1/(n−a) over coprime sets | Hard |

## No exact match (77 problems: open, but the trackers' statements differ slightly)

| Problem | What it asks | Why it's out of reach |
|---|---|---|
| [#51](https://www.erdosproblems.com/51) | Totient values a whose least preimage n_a has n_a/a → ∞ | Carmichael-type; open |
| [#65](https://www.erdosproblems.com/65) | Σ 1/(cycle lengths) ≫ log k | Open; partial results |
| [#80](https://www.erdosproblems.com/80) ⟲ | Book size in graphs where every edge is in a triangle | Estimate-type |
| [#87](https://www.erdosproblems.com/87) ⟲ | R(G) > (1−ε)^k R(k) for χ(G)=k? | Ramsey; open |
| [#161](https://www.erdosproblems.com/161) | Hypergraph discrepancy F^{(t)}(n,α) ($500) | Famous |
| [#168](https://www.erdosproblems.com/168) | Density of {n,2n,3n}-free sets; irrational? | Open |
| [#170](https://www.erdosproblems.com/170) | Sparse ruler constant lim F(N)/√N | Determine a constant; open |
| [#208](https://www.erdosproblems.com/208) ⟲ | Gaps between squarefree numbers | Part 1 now proven via ABC (site notes it); part 2 open |
| [#218](https://www.erdosproblems.com/218) | Consecutive prime gaps: density 1/2 each way | Prime-gap distribution; hard |
| [#261](https://www.erdosproblems.com/261) | n/2^n as a sum of distinct a/2^a | Open |
| [#264](https://www.erdosproblems.com/264) | Are 2^n or n! irrationality sequences? | Open |
| [#291](https://www.erdosproblems.com/291) | (a_n, L_n) = 1 and > 1 both infinitely often | One part now follows from Schanuel (site notes it); rest open |
| [#334](https://www.erdosproblems.com/334) ⟲ | n = a+b with both f(n)-smooth: best f | Estimate-type |
| [#342](https://www.erdosproblems.com/342) | Ulam sequence behaviour | Notoriously opaque |
| [#359](https://www.erdosproblems.com/359) ⟲ | Sequence avoiding sums of consecutive earlier terms: density | Open |
| [#365](https://www.erdosproblems.com/365) | Consecutive powerful numbers all from Pell equations? | Open |
| [#368](https://www.erdosproblems.com/368) | Largest prime factor of n(n+1) | Estimate-type |
| [#382](https://www.erdosproblems.com/382) ⟲ | Largest prime of a product interval appearing squared | Open |
| [#385](https://www.erdosproblems.com/385) ⟲ | F(n) = max (m + p(m)) > n eventually? | Prime-gap type; hard |
| [#400](https://www.erdosproblems.com/400) | Σ g_k(n) ~ c_k x log x | Project claims k=2 |
| [#409](https://www.erdosproblems.com/409) | Iterating φ(n)+1 to a prime | Open |
| [#413](https://www.erdosproblems.com/413) | m + ω(m) ≤ n for all m < n infinitely often | Open |
| [#417](https://www.erdosproblems.com/417) | Ratio of two totient-value counts | Open |
| [#420](https://www.erdosproblems.com/420) ⟲ | Divisor counts of factorials in short ranges | Open |
| [#425](https://www.erdosproblems.com/425) | Multiplicative Sidon sets: F(n) = π(n) + c n^{3/4}… | Project claims bounds |
| [#436](https://www.erdosproblems.com/436) | Consecutive k-th power residues: Λ(k,m) finite? | Paper claims k odd, m=3 |
| [#467](https://www.erdosproblems.com/467) ⟲ | Two-colour prime covering of [1,x] | Sieve; open |
| [#470](https://www.erdosproblems.com/470) | Odd weird numbers; infinitely many primitive weird | Famous; searched to 10^21 |
| [#507](https://www.erdosproblems.com/507) ⟲ | Heilbronn triangle problem α(n) | Famous; active |
| [#508](https://www.erdosproblems.com/508) ⟲ | Chromatic number of the plane | Famous; formal χ ≥ 6 claimed |
| [#544](https://www.erdosproblems.com/544) ⟲ | R(3,k+1) − R(3,k) → ∞ | Ramsey; open |
| [#545](https://www.erdosproblems.com/545) | Is R(G) maximised by near-complete graphs? | Ramsey; open |
| [#552](https://www.erdosproblems.com/552) | R(C4, star) ($100) | Ramsey; open |
| [#567](https://www.erdosproblems.com/567) ⟲ | Linear Ramsey for Q3, K_{3,3}, H5 | Ramsey; open |
| [#600](https://www.erdosproblems.com/600) ⟲ | Edges in many triangles: e(n,r) | Open |
| [#626](https://www.erdosproblems.com/626) ⟲ | Girth vs chromatic number limit | Open |
| [#644](https://www.erdosproblems.com/644) ⟲ | Pair-covering of k-sets: f(k,r) | Determine-type |
| [#654](https://www.erdosproblems.com/654) ⟲ | Distinct distances from one point, no 4 concyclic | Estimate-type |
| [#668](https://www.erdosproblems.com/668) | Number of unit-distance maximisers → ∞ | Geometry; open |
| [#669](https://www.erdosproblems.com/669) ⟲ | Lines through k points: F_k vs f_k | Estimate-type |
| [#679](https://www.erdosproblems.com/679) | ω(n−k) small for all k infinitely often | Hard sieve |
| [#680](https://www.erdosproblems.com/680) ⟲ | p(n+k) > k²+1 for some k | Hard |
| [#685](https://www.erdosproblems.com/685) | ω(C(n,k)) asymptotic in the middle range | Analytic; open |
| [#687](https://www.erdosproblems.com/687) | Jacobsthal-type covering Y(x) ($1000) | Famous |
| [#688](https://www.erdosproblems.com/688) ⟲ | ε_n for covering [1,n] with large primes | Open |
| [#704](https://www.erdosproblems.com/704) | Chromatic number of unit-distance graph in ℝ^n | Famous |
| [#711](https://www.erdosproblems.com/711) | max_m f(n,m) ≤ n^{1+o(1)} ($78) | Part 2 done; remaining bound hard |
| [#761](https://www.erdosproblems.com/761) ⟲ | Cochromatic vs dichromatic number | Open |
| [#766](https://www.erdosproblems.com/766) ⟲ | min ex(n;G) over (k,l)-graphs | Estimate-type |
| [#805](https://www.erdosproblems.com/805) ⟲ | Ramsey-type induced subgraphs threshold | Project claims negative answer |
| [#812](https://www.erdosproblems.com/812) ⟲ | R(n+1)/R(n) ≥ 1+c | Famous Ramsey |
| [#830](https://www.erdosproblems.com/830) ⟲ | Infinitely many amicable pairs | Famous |
| [#839](https://www.erdosproblems.com/839) | Sequences avoiding consecutive sums: limsup a_n/n = ∞? | Open |
| [#852](https://www.erdosproblems.com/852) | Long runs of distinct prime gaps | Prime-gap; hard |
| [#853](https://www.erdosproblems.com/853) | Smallest missing prime gap r(x) → ∞ | Prime-gap; hard |
| [#878](https://www.erdosproblems.com/878) | f(n), F(n) prime-power sums | Open |
| [#890](https://www.erdosproblems.com/890) | ω_k sums over blocks | Hard |
| [#929](https://www.erdosproblems.com/929) ⟲ | S(k) for smooth k-blocks of positive density | Estimate-type |
| [#950](https://www.erdosproblems.com/950) | Σ 1/(n−p): liminf 1, limsup ∞ | Hard |
| [#963](https://www.erdosproblems.com/963) | Dissociated subsets f(n) | Projects claim bounds |
| [#983](https://www.erdosproblems.com/983) | Prime-covering f(k,n) | Estimate-type |
| [#1013](https://www.erdosproblems.com/1013) | h_3(k) asymptotic | Hard |
| [#1060](https://www.erdosproblems.com/1060) | Solutions of kσ(k) = n | Hard |
| [#1065](https://www.erdosproblems.com/1065) ⟲ | Primes 2^k q+1 | Prime-pattern; worked here before |
| [#1072](https://www.erdosproblems.com/1072) ⟲ | f(p) = p−1 infinitely often (k!+1 ≡ 0) | Worked here before; hard |
| [#1074](https://www.erdosproblems.com/1074) | Density of Pillai-type sets | Hard |
| [#1082](https://www.erdosproblems.com/1082) | No-three-collinear sets: ⌊n/2⌋ distinct distances | Geometry; open |
| [#1084](https://www.erdosproblems.com/1084) | Unit distances with min separation in ℝ^d | Estimate-type |
| [#1085](https://www.erdosproblems.com/1085) ⟲ | Unit distance problem in ℝ^d | Famous |
| [#1093](https://www.erdosproblems.com/1093) | Deficiency of binomial coefficients | Open |
| [#1104](https://www.erdosproblems.com/1104) | Max χ of triangle-free n-vertex graphs | Hard Ramsey-type |
| [#1106](https://www.erdosproblems.com/1106) ⟲ | Prime factors of Π p(k) | Worked here before |
| [#1108](https://www.erdosproblems.com/1108) | Finitely many k-th powers among sums of factorials | Hard |
| [#1191](https://www.erdosproblems.com/1191) | Thin infinite Sidon sets ($1000) | Famous |
| [#1204](https://www.erdosproblems.com/1204) ⟲ | Admissible tuples A(k) | Worked here before |
| [#1206](https://www.erdosproblems.com/1206) | Sidon sets in cubes of size ≫ N | Hard |
| [#1209](https://www.erdosproblems.com/1209) | Prime shifts of fast sequences | Hard |

## Activity or claim (87 problems: open, with a recent claim or active work)

| Problem | What it asks | Why it's out of reach |
|---|---|---|
| [#10](https://www.erdosproblems.com/10) | Is every large n a prime plus at most k powers of 2? | Erdős called it 'probably unattackable'; forum claim exists (1 forum claim) |
| [#30](https://www.erdosproblems.com/30) | Sidon sets: h(N) = √N + O(N^ε)? ($1000) | Famous (1 forum claim) |
| [#39](https://www.erdosproblems.com/39) | Infinite Sidon set of density N^{1/2−ε}? ($500) | Famous |
| [#50](https://www.erdosproblems.com/50) | Schoenberg's φ-density f(c): no point with positive derivative? ($250) | Deep probabilistic number theory |
| [#61](https://www.erdosproblems.com/61) | Erdős–Hajnal conjecture | Famous; active progress on special H |
| [#64](https://www.erdosproblems.com/64) | Min-degree-3 graph has a cycle of length 2^k ($1000) | Erdős–Gyárfás; 3 forum claims (3 forum claims) |
| [#77](https://www.erdosproblems.com/77) | Value of lim R(k)^{1/k} ($250) | Famous Ramsey |
| [#84](https://www.erdosproblems.com/84) | Number of possible cycle sets f(n) = o(2^n)? | Forum claim exists (1 forum claim) |
| [#86](https://www.erdosproblems.com/86) | C4-free subgraphs of the hypercube: (1/2+o(1)) density? ($100) | Famous |
| [#102](https://www.erdosproblems.com/102) ⟲ | Many rich lines force a very rich line: estimate h_c(n) | Estimate; a formalisation claims h_c(n) → ∞ |
| [#122](https://www.erdosproblems.com/122) | Clustering of n+f(n) for arithmetic f | Project claims the τ case |
| [#128](https://www.erdosproblems.com/128) | Dense induced halves force a triangle ($250) | Forum claim exists (1 forum claim) |
| [#151](https://www.erdosproblems.com/151) | Clique transversal number of triangle-free graphs | Forum claim; checked to n=46 (1 forum claim) |
| [#153](https://www.erdosproblems.com/153) | Sidon sumset gaps: mean square gap → ∞? | Forum claim exists (1 forum claim) |
| [#160](https://www.erdosproblems.com/160) | Colourings with no 4-AP of ≤ 2 colours: estimate h(N) | Forum claims exist (2 forum claims) |
| [#187](https://www.erdosproblems.com/187) ⟲ | Longest monochromatic AP with difference d | Estimate-type |
| [#217](https://www.erdosproblems.com/217) | Distance multiplicities 1..n−1 in general position | Paper claims only bounded n possible |
| [#222](https://www.erdosproblems.com/222) ⟲ | Gaps between sums of two squares | Estimate-type |
| [#242](https://www.erdosproblems.com/242) | Erdős–Straus 4/n conjecture | Famous (1 forum claim) |
| [#251](https://www.erdosproblems.com/251) | Is Σ p_n/2^n irrational? | Irrationality; forum claim (1 forum claim) |
| [#263](https://www.erdosproblems.com/263) | Irrationality sequences: is 2^{2^n} one? | 3 forum claims (3 forum claims) |
| [#273](https://www.erdosproblems.com/273) | Covering system with moduli p−1, p ≥ 5 | ~20 GitHub projects; lcm ≥ 2.2×10^7 shown necessary (1 forum claim) |
| [#295](https://www.erdosproblems.com/295) | k(N) − (e−1)N → ∞ for Egyptian fractions | Forum claim exists (1 forum claim) |
| [#301](https://www.erdosproblems.com/301) | Largest set with no 1/a = Σ1/b_i | Project claims 179/240 bound (1 forum claim) |
| [#302](https://www.erdosproblems.com/302) | Largest set with no 1/a = 1/b+1/c | Forum claims exist (2 forum claims) |
| [#313](https://www.erdosproblems.com/313) | Σ 1/p_i = 1 − 1/m infinitely often? | Open |
| [#319](https://www.erdosproblems.com/319) | Largest A with a minimal zero signed reciprocal sum | Forum claim exists (1 forum claim) |
| [#329](https://www.erdosproblems.com/329) ⟲ | Max limsup density of infinite Sidon sets | Famous Sidon-type |
| [#357](https://www.erdosproblems.com/357) | Distinct consecutive-block sums: f(n) = o(n)? | Project claims √(n log n) (1 forum claim) |
| [#366](https://www.erdosproblems.com/366) | 2-full n with n+1 3-full | ABC (now proved) gives finiteness; a project claims none exist (1 forum claim) |
| [#383](https://www.erdosproblems.com/383) | Largest prime factor of Π(p²+i) is p, infinitely often | Forum claim exists (1 forum claim) |
| [#386](https://www.erdosproblems.com/386) | C(n,k) a product of consecutive primes infinitely often | Forum claim exists (1 forum claim) |
| [#411](https://www.erdosproblems.com/411) | n+φ(n) iterates: g_{k+r} = 2g_k | Forum claim exists (1 forum claim) |
| [#432](https://www.erdosproblems.com/432) ⟲ | Dense A+B with pairwise coprime elements | Open |
| [#451](https://www.erdosproblems.com/451) | Least n_k with no prime factor in (k,2k) | Paper claims bounds |
| [#452](https://www.erdosproblems.com/452) ⟲ | Long intervals where ω(n) > log log n | Estimate-type |
| [#475](https://www.erdosproblems.com/475) | Graham's rearrangement conjecture | Active; published candidate incomplete |
| [#478](https://www.erdosproblems.com/478) | ∣{k! mod p}∣ ~ (1−1/e)p | Forum claim; equidistribution is hard (1 forum claim) |
| [#483](https://www.erdosproblems.com/483) | Schur numbers f(k) < c^k? | Paper claims lower bound |
| [#503](https://www.erdosproblems.com/503) | Isosceles sets in ℝ^d | Active |
| [#536](https://www.erdosproblems.com/536) | No triple with equal pairwise lcm: f(N) | Forum claim exists (1 forum claim) |
| [#555](https://www.erdosproblems.com/555) ⟲ | Multicolour R_k(C_{2n}) | Determine-type |
| [#580](https://www.erdosproblems.com/580) | Loebl–Komlós–Sós | Forum claim exists (1 forum claim) |
| [#585](https://www.erdosproblems.com/585) ⟲ | No two edge-disjoint cycles on the same vertex set | Paper claims O(n log log n) |
| [#609](https://www.erdosproblems.com/609) | Monochromatic short odd cycle f(n) | Project claims n² (1 forum claim) |
| [#616](https://www.erdosproblems.com/616) | Local-to-global transversal bound | Project claims improved bound |
| [#634](https://www.erdosproblems.com/634) | Which n allow a triangle cut into n congruent triangles? ($25) | Classification; even n=19 unknown; 2 forum claims (2 forum claims) |
| [#657](https://www.erdosproblems.com/657) | No-isosceles sets: many distinct distances | Forum active |
| [#675](https://www.erdosproblems.com/675) | Translation property of sets of integers | Forum claim exists (1 forum claim) |
| [#699](https://www.erdosproblems.com/699) | A common prime ≥ i dividing C(n,i), C(n,j) | Paper claims special cases (2 forum claims) |
| [#700](https://www.erdosproblems.com/700) | min gcd(n, C(n,k)): characterise | Part 2 claimed; parts 1, 3 hard (1 forum claim) |
| [#709](https://www.erdosproblems.com/709) | Multiples spread over intervals: f(n) | Estimate-type |
| [#719](https://www.erdosproblems.com/719) | Every r-graph decomposes into K_{r+1}^r-free pieces… | Project claims large r (1 forum claim) |
| [#726](https://www.erdosproblems.com/726) | Σ 1/p over p with n mod p in (p/2,p) ~ ½ log log n for all n | Tao/Sawhney: needs zeta breakthrough (1 forum claim) |
| [#731](https://www.erdosproblems.com/731) | Least non-divisor of C(2n,n) for almost all n | Paper claims asymptotic (1 forum claim) |
| [#770](https://www.erdosproblems.com/770) | Coprimality of 2^n−1,…,h^n−1 | Needs gcd(2^n−1,3^n−1)=1 i.o., a known open problem (1 forum claim) |
| [#773](https://www.erdosproblems.com/773) | Sidon sets in squares: N^{1−o(1)}? | Formalisation claims N^{1−c} |
| [#778](https://www.erdosproblems.com/778) | Clique-colouring game on K_n | Best covers 3/4 of n; needs new strategy (1 forum claim) |
| [#789](https://www.erdosproblems.com/789) | Sum-distinct subsets h(n) | Claims exist (1 forum claim) |
| [#792](https://www.erdosproblems.com/792) | Sum-free subsets f(n) | Estimate-type (1 forum claim) |
| [#811](https://www.erdosproblems.com/811) | Balanced colourings force rainbow G | Project claims C6 |
| [#813](https://www.erdosproblems.com/813) ⟲ | 7-sets with triangles force cliques: h(n) | Project claims n^{8/19} |
| [#820](https://www.erdosproblems.com/820) | (2^n−1, 3^n−1) = 1 infinitely often? | Known hard open problem (1 forum claim) |
| [#837](https://www.erdosproblems.com/837) ⟲ | Hypergraph jumps A_k | Famous jump problem |
| [#854](https://www.erdosproblems.com/854) | Gaps in reduced residues of primorials | Forum claim exists (1 forum claim) |
| [#860](https://www.erdosproblems.com/860) | Prime-multiple spreading h(n) | Claims exist (2 forum claims) |
| [#866](https://www.erdosproblems.com/866) | Pairwise sums in dense sets g_k(N) | Estimate-type |
| [#892](https://www.erdosproblems.com/892) | Primitive sequences dominated by b_n: criterion | Classification; open |
| [#917](https://www.erdosproblems.com/917) | Critical k-chromatic graphs edge maximum | Project claims disproof for k=9 (1 forum claim) |
| [#934](https://www.erdosproblems.com/934) | Edge-distance problem h_t(d) | Forum claim exists (1 forum claim) |
| [#940](https://www.erdosproblems.com/940) | Integers not a sum of r r-powerful numbers | Forum claim exists (1 forum claim) |
| [#953](https://www.erdosproblems.com/953) | Integer-distance-free measurable sets | Forum active |
| [#959](https://www.erdosproblems.com/959) | Distance multiplicity sums | Claims exist (2 forum claims) |
| [#976](https://www.erdosproblems.com/976) | Large prime factors of f(m) | Estimate-type |
| [#982](https://www.erdosproblems.com/982) | Convex polygon vertex with ⌊n/2⌋ distances | Paper claims proof (Fishburn) (1 forum claim) |
| [#1052](https://www.erdosproblems.com/1052) | Finitely many unitary perfect numbers ($10) | Hard |
| [#1061](https://www.erdosproblems.com/1061) | σ(a)+σ(b) = σ(a+b) count | Paper claims negative answer (1 forum claim) |
| [#1063](https://www.erdosproblems.com/1063) | Least n_k with n−i ∣ C(n,k) for all but one i | Estimate-type; 2 forum claims (2 forum claims) |
| [#1066](https://www.erdosproblems.com/1066) | Unit-distance graphs with min separation g(n) | Estimate-type |
| [#1095](https://www.erdosproblems.com/1095) | g(k) estimate | Forum claim exists (1 forum claim) |
| [#1100](https://www.erdosproblems.com/1100) | Coprime consecutive divisors τ_⊥(n) | 2 forum claims (2 forum claims) |
| [#1103](https://www.erdosproblems.com/1103) | Squarefree sumsets: growth of A | Forum claim exists (1 forum claim) |
| [#1183](https://www.erdosproblems.com/1183) | Monochromatic lattices in subset colourings | Forum claim exists (1 forum claim) |
| [#1184](https://www.erdosproblems.com/1184) ⟲ | Large prime factors in blocks: Dickman ρ | Worked here before |
| [#1186](https://www.erdosproblems.com/1186) | Monochromatic k-APs δ_k | Main question ⇔ van der Waerden growth (1 forum claim) |
| [#1189](https://www.erdosproblems.com/1189) | Irredundant covering sets | Forum claim exists (1 forum claim) |
| [#1218](https://www.erdosproblems.com/1218) | GCH partition relation for ℵ_{β+1} | Set theory; forum claim (1 forum claim) |

## Conflicting result (15 problems: trackers disagree on the status)

| Problem | What it asks | Why it's out of reach |
|---|---|---|
| [#177](https://www.erdosproblems.com/177) ⟲ | Discrepancy over APs of difference d: smallest h(d) | Paper claims d^{1/2+o(1)}; conflicting records |
| [#256](https://www.erdosproblems.com/256) | max ∣Π(1−z^{a_i})∣ lower bound f(n) | Conflicting records; analysis |
| [#265](https://www.erdosproblems.com/265) | Growth when Σ1/a_n and Σ1/(a_n−1) both rational | Conflicting records; forum claim (1 forum claim) |
| [#332](https://www.erdosproblems.com/332) ⟲ | When does the set of repeated differences have bounded gaps? | Conflicting records |
| [#338](https://www.erdosproblems.com/338) | Restricted order of bases | Conflicting records; forum claim (1 forum claim) |
| [#468](https://www.erdosproblems.com/468) ⟲ | Divisor partial-sum sets | Conflicting records |
| [#635](https://www.erdosproblems.com/635) | Sets where b−a ∤ b for gaps ≥ t: (1/2+o(1))N? | Conflicting records; claimed affirmative (Tao: follows quickly) |
| [#684](https://www.erdosproblems.com/684) | Smallest k with u > n² in C(n,k) = uv | Conflicting; (log n)² shown (1 forum claim) |
| [#706](https://www.erdosproblems.com/706) ⟲ | Multi-distance graph colouring L(r) | Conflicting records |
| [#791](https://www.erdosproblems.com/791) ⟲ | Additive bases of {0..n}: g(n) ~ 2√n? | Conflicting records |
| [#1045](https://www.erdosproblems.com/1045) | Maximal Δ for diameter-2 sets: regular polygon? | Project claims large odd n (1 forum claim) |
| [#1088](https://www.erdosproblems.com/1088) ⟲ | Distinct-distance subsets in ℝ^d | Conflicting records |
| [#1120](https://www.erdosproblems.com/1120) | Shortest path in lemniscate sets | Conflicting records |
| [#1172](https://www.erdosproblems.com/1172) | GCH partition relations | Conflicting; set theory |
| [#1207](https://www.erdosproblems.com/1207) ⟲ | Isosceles-free subsets P_d(n) | Worked here before |

## One-sided (14 problems: only one direction or one tracker says open)

| Problem | What it asks | Why it's out of reach |
|---|---|---|
| [#474](https://www.erdosproblems.com/474) | 3-colouring ℝ² under set-theoretic hypotheses ($100) | Set theory (one-sided) |
| [#501](https://www.erdosproblems.com/501) | Independent sets for small-measure set maps | Set theory (one-sided); claims (1 forum claim) |
| [#595](https://www.erdosproblems.com/595) | K4-free graph not a countable union of triangle-free ($250) | One-sided; formalisation claims a construction |
| [#601](https://www.erdosproblems.com/601) | Path or independent set of type α ($500) | Set theory; project claims classification |
| [#736](https://www.erdosproblems.com/736) | Finite-subgraph compactness of ℵ₁-chromatic graphs | One-sided; paper claims counterexample |
| [#739](https://www.erdosproblems.com/739) | Subgraphs of every intermediate chromatic cardinality | Set theory; consistency results |
| [#740](https://www.erdosproblems.com/740) | Odd-cycle-free subgraphs of full chromatic number | Paper claims ZFC counterexample (2 forum claims) |
| [#918](https://www.erdosproblems.com/918) | ℵ₂-chromatic with small subgraphs countably chromatic | Set theory; project claims part 2 |
| [#1154](https://www.erdosproblems.com/1154) | Rings of every Hausdorff dimension | Paper claims independence (1 forum claim) |
| [#1168](https://www.erdosproblems.com/1168) | ℵ_{ω+1} partition relation without GCH | Set theory |
| [#1169](https://www.erdosproblems.com/1169) | ω₁² ↛ (ω₁², 3)² | Set theory |
| [#1171](https://www.erdosproblems.com/1171) | ω₁² → (ω₁ω, 3,…,3)² | Paper claims proof |
| [#1174](https://www.erdosproblems.com/1174) | K4-free graphs forcing monochromatic K3 | Set theory |
| [#1176](https://www.erdosproblems.com/1176) | Edge-colourings of ℵ₁-chromatic graphs | Paper claims independence |
