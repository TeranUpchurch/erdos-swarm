import re,io,contextlib
src=open('v.py').read()
exec(src.split('# all transversal gadgets')[0].replace("print(H)",""))
exec("g="+src.split("\ng=",1)[1].split('chk("S4511"')[0])
out=open('../constructions.md','a')
def dump(n,E): out.write(f"\n```\n# {n}: {len(E)} edges, 0-based\n"+" ".join("{"+",".join(map(str,e))+"}" for e in E)+"\n```\n")
dump("Seymour-Toft 4-uniform, v=11",S); dump("Abbott-Hanson 5-uniform AHT, v=17",H); dump("S(4,5,11), v=11",W)
