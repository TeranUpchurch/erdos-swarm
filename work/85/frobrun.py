"""usage: python frobrun.py timeout q:k:cycles[:flag] ..."""
import subprocess, sys
for a in sys.argv[2:]:
    p = a.split(':'); subprocess.run([sys.executable, 'frob.py', p[0], p[1], p[2], sys.argv[1]] + p[3:])
