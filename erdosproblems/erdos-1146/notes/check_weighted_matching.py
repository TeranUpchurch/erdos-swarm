"""Exact price and scalar checks. Desktop Codex, 2027-01-01."""
from itertools import product


def orbit_tests():
    costs = [[None,1,0],[0,2,4],[0,1,0]]
    count = 0
    for f in product(range(2),repeat=4):
        edges = [(x,y) for x in range(4) for y in range(4) if f[x]<f[y]]
        for selected in product(range(2),repeat=len(edges)):
            vertices = [x for e,t in zip(edges,selected) if t for x in e]
            if len(vertices)!=len(set(vertices)):
                continue
            for A in product(range(2),repeat=4):
                if any(A[x]>A[y] and not t for (x,y),t in zip(edges,selected)):
                    continue
                g = [a-b for a,b in zip(f,A)]
                e = max(g)-min(g)==2
                row = 0 if e else 1 if max(g)>min(g) else 2
                p = sum(A)
                price = sum((A[y]-A[x])*(1+2*t) for (x,y),t in zip(edges,selected))
                assert 2*p*(4-p)-price-8*e >= costs[row][min(p,4-p)]
                count += 1
    return count


def scalar(n):
    count = 0
    for m in range(3*n//4+1):
        for w in range(n-m+1):
            need = min(9*m*m,(6*m+4*w)**2-36*m*n)
            for a,b in product((1,2),range(3)):
                assert 18*m*w*(a-b)**2+9*m*n*(a==1)+18*w*n*b >= 2*need
                count += 1
    return count


if __name__ == '__main__':
    print(orbit_tests(),scalar(512))
