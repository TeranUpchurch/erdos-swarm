import numpy as np,sys
def key(x,mode=0):
    if x==0: return (0,0,0)
    k=abs(x).bit_length()-1; side=(1 if x>0 else -1)*(-1)**k
    y=x%(1<<40); r=int(format(y,'040b')[::-1],2)  # lowest bit most significant
    return (side*(k+1), side*r if mode==0 else r,0)
def check(M,mode,show=8):
    xs=sorted(range(-M,M+1),key=lambda x:key(x,mode)); pos=np.empty(2*M+1,int)
    for i,x in enumerate(xs): pos[x+M]=i
    bad=0; ex=[]
    for d in range(1,2*M//3+1):
        p=pos; a,b,c,e=p[:-3*d],p[d:-2*d],p[2*d:-d],p[3*d:]
        w=np.nonzero(((a<b)&(b<c)&(c<e))|((a>b)&(b>c)&(c>e)))[0]
        bad+=len(w)
        for i in w[:2]:
            if len(ex)<show: ex.append([int(i-M+j*d) for j in range(4)])
    return bad,ex
if __name__=='__main__':
    for M in (20,100,1000,5000):
        for m in (0,1): print(M,m,check(M,m))
