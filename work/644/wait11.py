# usage: python wait11.py secs file...   sleep, then summarise the progress files of cells11 (won / split counts and the last lines)
import sys, time
T = time.time(); n = float(sys.argv[1])
while time.time()-T < n:
    time.sleep(5)
    if all('part' in open(f).read()[-3000:].split('\n')[-2] for f in sys.argv[2:] if open(f).read().count('\n') > 1) and time.time()-T > 10: break
print(time.strftime('%d %H:%M'))
for f in sys.argv[2:]:
    L = open(f).read().split('\n'); print(sum('WON' in x for x in L), 'won', sum('split' in x for x in L), 'split'); print('\n'.join(L[-5:]))
