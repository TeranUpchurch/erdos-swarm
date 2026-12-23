import re, sys
t = open('prior_art.log.jsonl', encoding='utf8').read()
last = -10**9; n = 0
for m in re.finditer(sys.argv[1], t):
    if m.start() - last < 1200: continue
    last = m.start(); n += 1
    print('@@', m.start(), t[max(0, m.start()-250):m.start()+450].encode('ascii', 'replace').decode())
    if n >= int(sys.argv[2]): break
