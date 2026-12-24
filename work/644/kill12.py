# stop my own search processes: python kill12.py scriptname
import subprocess, sys, os
s = subprocess.run(['powershell', '-NoProfile', '-Command', "Get-CimInstance Win32_Process -Filter \"name='python.exe'\" | ForEach-Object { \"$($_.ProcessId)|$($_.CommandLine)\" }"], capture_output=True, text=True).stdout
for l in s.splitlines():
    if '|' not in l: continue
    p, c = l.split('|', 1)
    if len(sys.argv) > 1 and ' '+sys.argv[1] in c and 'kill12' not in c: print('stop', l); os.kill(int(p), 9)
    else: print('keep', l[:150])
