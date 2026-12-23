"""usage: python runall.py n d timeout G1 G2 ..."""
import subprocess, sys
n, d, t = sys.argv[1:4]
for g in sys.argv[4:]:
    subprocess.run([sys.executable, 'lift.py', g, n, d, t])
