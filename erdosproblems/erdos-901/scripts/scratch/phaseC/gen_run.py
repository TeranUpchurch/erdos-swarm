from sym import *
out=open('results_gen.txt','a')
def log(s): print(s,flush=True); out.write(s+'\n'); out.flush()
L=graphs(7)
FIVE=[(0,1),(2,3),(4,5),(6,7),(8,9)]
log(f"check sym LP: 5K2 w=10 pure={lp_instance('fano',FIVE,10,0)[0]:.4f}")
for k in [5,4,6,3,2,7]:
    budget=50-7*k; res=[]
    for G in L[k]:
        G=nx.convert_node_labels_to_integers(G); E=[tuple(sorted(e)) for e in G.edges()]
        p=G.number_of_nodes(); w=max(12,p); t=time.time()
        v,nu=lp_instance('fano',E,w,4); res.append((v,E,w))
        log(f"gen k={k} E={E} w={w} |U|={nu} LP={v:.3f} {'<=BUDGET' if v<=budget+1e-6 else 'pruned'} {time.time()-t:.0f}s")
    res.sort()
    log(f"gen SUMMARY k={k} graphs={len(res)} budget g<={budget} survivors={sum(r[0]<=budget+1e-6 for r in res)} minLP={res[0][0]:.3f} total>={7*k+math.ceil(res[0][0]-1e-6)} at E={res[0][1]}")
