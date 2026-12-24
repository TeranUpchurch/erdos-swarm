import json,sys
# print assistant texts, thinking and tool results compactly from the focus log
a,b=int(sys.argv[1]),int(sys.argv[2]); lim=int(sys.argv[3]) if len(sys.argv)>3 else 1500
L=open('focus_solver.log.jsonl',encoding='utf8',errors='replace').read().splitlines()
print(len(L))
for i in range(a,min(b,len(L))):
    try: d=json.loads(L[i])
    except Exception: continue
    m=d.get('message')
    if not isinstance(m,dict): continue
    c=m.get('content')
    if isinstance(c,str): print(i,'STR',c[:lim]); continue
    for x in c or []:
        t=x.get('type')
        if t=='text': print(i,'TEXT',x['text'][:lim])
        elif t=='thinking': print(i,'THINK',x.get('thinking','')[:lim])
        elif t=='tool_use': print(i,'USE',json.dumps(x['input'])[:300])
        elif t=='tool_result': print(i,'RES',str(x.get('content'))[:lim])
