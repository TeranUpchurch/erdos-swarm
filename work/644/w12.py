# wait (at most s seconds, stops early when a file grows a line containing 'NOT') and show the ends of the outputs:  python w12.py s nchars id id ...
import sys, time, glob, os
s = float(sys.argv[1]); n = int(sys.argv[2]); T = time.time()
fs = [glob.glob('F:/Temp/claude/*/*/tasks/%s.output' % i)[0] for i in sys.argv[3:]]
rd = lambda f: open(f, encoding='utf8', errors='replace').read()
while time.time()-T < s and not all(' NOT ' in rd(f) or 'Error' in rd(f) for f in fs): time.sleep(2)
print(time.strftime('%H:%M:%S'))
for f in fs: print('==', os.path.basename(f), '\n'+rd(f)[-n:])
