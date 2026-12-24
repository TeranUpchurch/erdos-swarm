# stop only this round's own cells11.py runs in this folder (their results are saved after every cell).  usage: python stop11.py [go]
import subprocess, sys, json, os
o = subprocess.run(['powershell', '-NoProfile', '-Command', "Get-CimInstance Win32_Process -Filter \"Name like 'python%'\" | Select-Object ProcessId,CommandLine | ConvertTo-Json"], capture_output=True, text=True).stdout
L = json.loads(o); L = L if isinstance(L, list) else [L]
for x in L:
    c = x['CommandLine'] or ''; mine = 'cells11.py 137/200 B' in c
    print(x['ProcessId'], 'MINE' if mine else 'other', c[-70:])
    if mine and sys.argv[1:] == ['go']: os.kill(x['ProcessId'], 9); print('  stopped')
