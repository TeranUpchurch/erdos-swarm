# summary of umap11 output files: python usum11.py file ...
import sys, re
for f in sys.argv[1:]:
    W = {}; L = []
    for s in open(f, encoding='utf-8'):
        m = re.match(r'\[([\d., ]+)\] (\w+) ?(.*)', s)
        if not m:
            if 'points' in s: print(s.strip())
            continue
        z, w, o = m.groups()
        if w != 'LOST': W.setdefault(w, []).append(z)
        else:
            c = sorted((float(v), n, 'P' if 'proved' in p else 't') for n, v, p in re.findall(r"\('(\w+)', 'lose ([\d.]+)', \d+, \d+, '(\w+)'\)", o)); L.append((z, c[:3], 'TIME' in o))
    print('WON', {k: len(v) for k, v in W.items()}); print('  ', {k: v for k, v in W.items() if k != 'T'})
    print('LOST', len(L))
    for x in L: print('  ', x[0], ' '.join('%s%.3f%s' % (n, v, p) for v, n, p in x[1]), 'TIME' if x[2] else '')
