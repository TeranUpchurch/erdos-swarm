from sym import *
for k,E in ((4,[(0,1),(2,3),(4,5),(6,7)]),(5,[(0,1),(2,3),(4,5),(6,7),(8,9)])):
    for w in range(max(8,2*k),16 if k==4 else 14):
        t=time.time()
        print(k,w,"mixed LP",lp_instance('fano',E,w,4)[0],"maxcore1",lp_instance('fano',E,w,1)[0],"maxcore2",lp_instance('fano',E,w,2)[0],"pure",lp_instance('fano',E,w,0)[0],f"{time.time()-t:.0f}s",flush=True)
