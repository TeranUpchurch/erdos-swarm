"""Exact sanity checks for the band argument. No search for a witness.
These tests cannot verify the analytic theorem or the infinite conjecture.
"""
from fractions import Fraction
from math import factorial
from sys import argv


def require(ok):
    if not ok:
        raise AssertionError("band check failed")


def band(M):
    values = []
    a = M.bit_length()-1
    h = 1 << a
    while a >= 0:
        require(M < 2*h <= 2*M)
        values.append(h)
        h *= 3
        while h > M and a >= 0:
            h >>= 1
            a -= 1
    require(len(values) == len(set(values)))
    return values


def displacement(d, y):
    # Find a sample return in [1/(32y),1/(16y)] in absolute log base 2.
    # Both inequalities are checked by raising a rational to an integer power.
    for t in range(d, 20000, d):
        power = 3**t
        m0 = power.bit_length()-1
        for m in (m0, m0+1):
            if m % d:
                continue
            a, b = sorted((power, 2**m))
            if 2*a**(32*y) <= b**(32*y) <= 4*a**(32*y):
                return t, m
    raise AssertionError("sample return not found")


def dist(n, d):
    a = n % d
    return Fraction(min(a, d-a), d)


def returns():
    checked = 0
    for w, d, y in [(1,1,1), (1,1,4), (5,4,1), (7,6,2), (13,12,1)]:
        require(pow(2,d,w)==pow(3,d,w)==1%w)
        t, m = displacement(d,y)
        M = 3**(12*t+150) + 71
        B = band(M)
        N = len(B)
        left, right = (N+2)//3, 2*N//3
        denom = 2**(N//4)*3**(N//4)*w
        count = 0
        for b in range(left, right-t+1, max(1,(right-left-t)//32)):
            h, g = B[b], B[b+t]
            if not (M**4 <= 8*h**4 and 2*h**4 <= M**4):
                continue
            require(g*2**m == h*3**t)
            require((g-h)%denom == 0)
            require(Fraction(1,128)<=Fraction(y*abs(g-h),M)<=Fraction(1,8))
            for num in (M*11+denom*y, M*11-denom*y):
                require(max(dist(h*num,M*denom),dist(g*num,M*denom))>=Fraction(1,256))
            count += 1
        require(count>0)
        checked += count
    print("PASS: rational returns and two-phase separation on", checked, "pairs")


def coefficients():
    # Coarse outer endpoints for the absolute Taylor coefficients.
    # Use 1/2 <= log(2) <= 1 and P large relative to k.
    checked = 0
    for k in [200,201,217,250,300]:
        P = 2**96
        J = [j for j in range(1,k+1) if 76*k<=100*j<=83*k]
        require(1000*len(J)>=65*k and 1000*sum(J)>48*k*k)
        for j in J:
            lower = Fraction(P**(2*k),2*(2*P**4)**j*factorial(j))
            upper = Fraction((P+1)**(2*k)*2**j,P**(4*j)*factorial(j))
            for x in [lower,upper]:
                q = x.denominator // x.numerator
                require(P**(5*j) <= q**4 <= P**(7*j))
                require(abs(Fraction(1,q)-x) <= Fraction(1,q*q))
                checked += 1
    print("PASS: coefficient endpoints and rational approximations on",checked,"samples")


def shifts():
    # Just check the no-wrap identity used in the large-offset argument.
    checked = 0
    for P,t,m in [(2,12,19),(3,53,84),(4,306,485)]:
        M = 3**(5*t*P**2+10)
        B = band(M)
        left, right = (len(B)+2)//3, 2*len(B)//3
        for b in range(left, right-t*P**2+1, max(1,(right-left-t*P**2)//24)):
            for x in range(1,P+1):
                for y in range(1,P+1):
                    candidate = B[b]*3**(t*x*y)
                    scale = 2**(m*x*y)
                    if M*scale < 2*candidate <= 2*M*scale:
                        require(B[b+t*x*y]*scale == candidate)
                        checked += 1
    require(checked>100)
    print("PASS: multiplicative shift identities on",checked,"samples")


if __name__ == "__main__":
    jobs = {"returns": returns, "coefficients": coefficients, "shifts": shifts}
    for name in argv[1:] or jobs:
        jobs[name]()
