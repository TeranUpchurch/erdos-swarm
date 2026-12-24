import json,sys
n=int(sys.argv[1]); out=[]
for l in open('focus_solver.log.jsonl',encoding='utf8',errors='replace'):
    try: d=json.loads(l)
    except Exception: continue
    m=d.get('message') or {}
    c=m.get('content') if isinstance(m,dict) else None
    if isinstance(c,str): out.append(('TXT',c)); continue
    for x in c or []:
        if x.get('type')=='text': out.append(('TXT',x['text']))
        elif x.get('type')=='tool_use': out.append(('USE',json.dumps(x['input'])[:500]))
        elif x.get('type')=='tool_result':
            y=x.get('content'); y=y if isinstance(y,str) else ' '.join(z.get('text','') for z in y or [])
            out.append(('RES',y[-1100:]))
for k,x in out[-n:]: print(k,x.encode('ascii','replace').decode(),'\n')
