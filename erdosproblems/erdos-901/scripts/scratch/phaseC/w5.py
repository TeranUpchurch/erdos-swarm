from sym import *
for k,E,ws in ((4,[(0,1),(2,3),(4,5),(6,7)],range(15,21)),(5,[(0,1),(2,3),(4,5),(6,7),(8,9)],range(13,17))):
    for w in ws:
        print(k,w,"pure LP",lp_instance('fano',E,w,0)[0],flush=True)
        if k==5: print(k,w,"mixed LP",lp_instance('fano',E,w,4)[0],flush=True)
