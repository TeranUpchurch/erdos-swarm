# Erdős 422: partial results (growth of Q from an upper bound alone)

**Not a solution.** Whether Q misses infinitely many integers remains open, as does whether Q is defined for all n.

Q(1)=Q(2)=1, Q(n)=Q(n-Q(n-1))+Q(n-Q(n-2)). Throughout, Q is assumed to be defined for all n. (If it is not, it takes
finitely many values and trivially misses infinitely many integers.) Write a_n=n-Q(n-1), b_n=n-Q(n-2), the *parents* of n.
Totality gives 1 <= a_n,b_n <= n-1, so 1 <= Q(k) <= k for all k. All proofs below use only totality, Q>=1 and the recurrence,
except Theorem 4, which uses computed values.

## Theorem 1 (a value taken infinitely often forces almost maximal terms)
If some value is taken infinitely often, there is a constant B such that for infinitely many n
   Q(n-1) >= n-B,  Q(n-2) >= n-B,  Q(n-3) <= 2B-2.
Hence if n-Q(n) -> infinity (in particular if limsup Q(n)/n < 1), then Q(n) -> infinity and every integer is taken only
finitely often.

*Proof.* Let V be the least value taken infinitely often. The set {k: Q(k)<V} is finite; let B>=2 bound it. If Q(n)=V, then
Q(a_n)+Q(b_n)=V with both terms >=1, so both terms are <V and a_n,b_n<=B. This is the claim for Q(n-1), Q(n-2).
For the third term put a=a_n, b=b_n and take n>=6. Since a_{n-1}=n-1-Q(n-2)=b-1,
   n-a = Q(n-1) = Q(b-1)+Q(n-1-Q(n-3)) <= (b-1)+(n-1-Q(n-3)),
so Q(n-3) <= a+b-2 <= 2B-2. Finally, if n-Q(n)->infinity then Q(n-1)>=n-B cannot hold for infinitely many n, so no value is
taken infinitely often. QED

## Theorem 2 (dichotomy)
Let beta=limsup Q(n)/n. Then beta>=1/2. If beta<1, then for every eps>0
   Q(n) >= n^{kappa-eps} for all large n,  where kappa = log 2 / log(1/(1-beta)) in (0,1].
So **either limsup Q(n)/n = 1, or Q grows at least like a fixed positive power of n** and #{n: Q(n)<=m} = O(m^{1/kappa+eps}).

*Proof.* Let beta<1, beta<g<1, t=1-g, and take N with Q(k)<=gk for k>=N. For x>0 let m(x)=min{Q(k): k>=x}>=1.
Let x>=N+2 and n>=x/t. Then n-1,n-2>=N, so a_n,b_n >= n-g(n-1) > tn >= x, and Q(n)=Q(a_n)+Q(b_n)>=2m(x). Thus
m(x/t)>=2m(x), and by iteration m(x_0 t^{-j})>=2^j, where x_0=N+2. Hence Q(n)>=c n^{log2/log(1/t)} with c>0 for n>=x_0.
Letting g decrease to beta gives the bound with kappa (if beta=0, the exponent is arbitrarily large). If beta<1/2, we may take
t>1/2, and the exponent exceeds 1, contradicting Q(n)<=n. So beta>=1/2 and kappa<=1. The count follows at once. QED

## Theorem 3 (a one-sided upper bound near n/2 gives a linear lower bound)
If Q(n) <= n/2 + C n^alpha for all large n, with some C>0 and 0<alpha<1, then Q(n) >= c n for some c>0 and all n>=1.

*Proof.* Fix gamma in (alpha,1), g(x)=x+x^gamma (increasing), w=C n^alpha. For n large, both parents are
>= n-(n-1)/2-w >= n/2-w >= n/3. If Q(k)>=c g(k) at both parents, then
   Q(n) >= 2c g(n/2-w) = c( n - 2w + 2^{1-gamma} (1-2w/n)^gamma n^gamma ).
Since 2^{1-gamma}>1, 2w/n->0 and w=o(n^gamma), there is n_1 (independent of c) such that for n>=n_1 the right side is >= c g(n).
Choose c>0 with Q(k)>=c g(k) for 1<=k<n_1. Strong induction gives Q(n)>=c g(n)>=cn for all n. QED

No lower bound and no bound on the jumps Q(n)-Q(n-1) is assumed.

## Theorem 4 (what it takes for a numerically missed integer to appear)
Let N=8*10^6, x_0=N/4, mu=min{Q(k): x_0<=k<=N}. Computation (`check.py`) gives mu=915916, and exactly 124984 positive integers
v<mu (7, 13, 15, 18, 27, 29, 34, ...) are not among Q(1),...,Q(N). If any of these v is ever attained, then there is
n>N with
   Q(n-1) > 3n/4,  Q(n-2) > 3n/4,  Q(n-3) < n/2.
In particular, if Q(k)<=3k/4 for all k>=N (computed: this holds for 2<=k<=N), then all 124984 integers are omitted.

*Proof.* If v is attained, some n>N has Q(n)<mu; take the least one. Then Q(k)>=mu for x_0<=k<n. Both parents have values
< Q(n) < mu, so both parents are < x_0. So Q(n-1),Q(n-2) > n-x_0 > 3n/4, and as in Theorem 1
Q(n-3) <= a_n+b_n-2 < 2x_0 = N/2 < n/2. QED

## What remains
- Infinitely many omissions: untouched. The theorems give conditional permanence of omissions, not production of new ones.
- Excluding limsup Q(n)/n=1 (Golomb's solution from 3,2,1 has this limsup and takes the value 3 infinitely often, so the
  initial values 1,1 must be used).
- The proofs are short and elementary. Novelty was judged only against `prior_art.md`, which lists growth to infinity as unproved
  without a linear lower bound or a jump bound. A literature check is needed before calling them new in public.
