# Numerical sanity checks for partial.md
from array import array
N = 8_000_000
Q = array('l', [0, 1, 1])
ap = Q.append
for n in range(3, N+1): ap(Q[n-Q[n-1]]+Q[n-Q[n-2]])
assert list(Q[1:17]) == [1,1,2,3,3,4,5,5,6,6,6,8,8,8,10,9]
# last n with 4Q(n) > 3n, last with 3Q(n) > 2n
print('last n with Q>3n/4:', max(n for n in range(1, N+1) if 4*Q[n] > 3*n), ' last with Q>2n/3:', max(n for n in range(1, N+1) if 3*Q[n] > 2*n))
print('max Q/n on [N/2,N]:', max(Q[n]/n for n in range(N//2, N+1)), 'min:', min(Q[n]/n for n in range(N//2, N+1)))
# Theorem 1 mechanism: Q(n) >= 2*min Q on [ceil(n/4), n-1] for n>=n0
suf = array('l', Q);
for n in range(N-1, 0, -1): suf[n] = min(Q[n], suf[n+1])
bad = [n for n in range(3, N+1) if 4*Q[n-1] <= 3*n and 4*Q[n-2] <= 3*n and Q[n] < 2*suf[(n+3)//4]]
print('violations of doubling step:', len(bad))
# Lemma (small return): Q(n-3) <= a+b-2
bad = [n for n in range(6, N+1) if Q[n-3] > (n-Q[n-1])+(n-Q[n-2])-2]
print('violations of Q(n-3)<=a+b-2:', len(bad))
# Corollary: x0=N/4, mu=min Q on [x0,N]; values < mu not attained up to N are omitted forever if Q(n)<=3n/4 beyond N
x0 = N//4; mu = min(Q[n] for n in range(x0, N+1)); S = set(Q[1:])
M = [v for v in range(1, mu) if v not in S]
print('mu', mu, 'omitted below mu', len(M), 'ratio', len(M)/mu, 'first', M[:12])
