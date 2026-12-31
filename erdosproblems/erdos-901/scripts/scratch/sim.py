exec(open('ah.py').read().split('for swap')[0])
M=[sum(1<<x for x in e) for e in build(False)]
n=0
def go(k,m):
    global n; n+=1
    if any(e&((1<<k)-1)==0 and (m&e==e or m&e==0) for e in M): return True
    if k==0: return False
    return go(k-1,m) and go(k-1,m|(1<<(k-1)))
print(go(17,0),n)
