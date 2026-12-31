"""Verify signed-digit patterns and the replacement numerator with integer arithmetic."""
def test(p,q,H,a):
    rows=[]
    for l in range(2*H):
        prev=0
        m=1
        pos=neg=0
        for h in range(1,H+1):
            old=m
            m*=p
            rem=(a*pow(q,l,m)+m//2)%m-m//2
            c=(rem-prev)//old
            assert c in (-1,0,1) and c*old==rem-prev
            pos=2*pos+int(c==1)
            neg=2*neg+int(c==-1)
            prev=rem
        rows.append((pos,neg))
    t=0
    while p**(t+1)<=H:t+=1
    bits=range(5,t+1,2) if p==2 else range(2,t+1)
    assert len({tuple((pos>>(H-h))&1 for h in bits) for pos,_ in rows[:H]})==2**len(bits)
    B=H//3
    count=0
    for j in range(1,H):
        val=q**j-1
        v=0
        while val%p==0:
            val//=p
            v+=1
        if B+v>H:continue
        changed=[((x^u)|(y^w)).bit_count() for (x,y),(u,w) in zip(rows,rows[j:])]
        detects=[0]*(2*H-j)
        for h in range(1,B+1):
            m=p**h
            rem=a*val%m
            for l in range(len(detects)):
                detects[l]+=24*min(rem,m-rem)>=m
                rem=rem*q%m
        for r in range(H-j):
            assert sum(detects[r:r+3*B])<=4*24**2*sum(changed[r:r+H])
            count+=1
    return count

if __name__=="__main__":
    print(sum(test(p,q,H,a) for p,q in [(2,3),(3,2)]
              for H in (24,64,128) for a in (1,5,41)))
