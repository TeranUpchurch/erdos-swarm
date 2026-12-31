"""Enumerate the one-cut recurrence. Fix a missing target at zero by rotation."""
from check_lift_blocks import Q,cheeger,smooth,coherent

def scan(n,S):
    E=[(x,(x+s)%n,(x+s)//n%2) for x in range(n) for s in S]
    c=cheeger(n,{s%n for s in S})
    best=c
    witness=None
    count=0
    pred=[0]*n
    for x,y,t in E:pred[y]|=1<<x
    for P in range(2,1<<n,2):
        p=P.bit_count()
        if 2*p<=n or not (P&pred[0]):continue
        D=sum(1<<i for i in range(n) if P&pred[i])&~P
        e=D.bit_count()
        B=D
        while B:
            count+=1
            T=B
            A=0
            while T:
                bit=T&-T
                A|=pred[bit.bit_length()-1]
                T-=bit
            A&=P
            a=A.bit_count()
            b=B.bit_count()
            den=n-abs(2*p-a-n)
            num=2*e+a-b
            if 2*(p-a)<n and num*best.denominator<den*best.numerator:
                I={x for x in range(n) if A>>x&1}
                J={x for x in range(n) if B>>x&1}
                if coherent(n,E,I,J):
                    best=Q(num,den)
                    witness=(P,A,B)
            B=(((B-2)&D) if B!=1 else 0)
    print(n,len(S),count,c,best,witness,flush=True)
    if n<=8:assert best==cheeger(2*n,S)

if __name__=='__main__':
    for n in (4,8,16):
        for S in (smooth(2*n)-{2*n},{0}|{1<<i for i in range(n.bit_length())}):scan(n,S)
