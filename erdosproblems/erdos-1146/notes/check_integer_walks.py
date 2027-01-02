"""Integer multiplier bookkeeping. Desktop Codex, 2027-01-02."""
from itertools import product
from math import comb,prod
from fractions import Fraction


def ball(d,r):
    return sum(2**j*comb(d,j)*comb(r,j) for j in range(min(d,r)+1))


def test():
    for d in range(1,5):
        for r in range(1,7):
            assert ball(d,r)==sum(sum(map(abs,v))<=r for v in product(range(-r,r+1),repeat=d))
    for d in (2,4,8,16,32,128):
        for l in range(2,11):
            R=d*l*l
            assert ball(d,R+2*l)*(R-d)**d<=ball(d,R)*(R-d+2*l)**d
    primes=[2,3,5,7,11]
    m=12
    l=4
    w=l**4
    b=8*m*l**5
    def vector(n):
        a=[]
        for p in primes:
            k=0
            while n%p==0:
                k+=1
                n//=p
            a.append(k)
        assert n==1
        return a
    ratios={Fraction(i,j) for i,j in product(range(1,m+1),repeat=2)}
    for r in ratios:
        assert sum(abs(a-b0) for a,b0 in zip(vector(r.numerator),vector(r.denominator)))<=2*l
    count=0
    for c in (3*w,5*w):
        M=prod(primes)**c
        for r in ratios:
            H=M*r
            assert H.denominator==1
            for p in range(1,m+1):
                assert not H.numerator%p and H.numerator.bit_length()<b
                count+=1
    print(len(ratios),count)


if __name__=="__main__":
    test()
