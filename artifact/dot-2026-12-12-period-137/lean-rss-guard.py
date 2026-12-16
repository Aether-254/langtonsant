#!/usr/bin/env python3
from pathlib import Path
import os, signal, subprocess, sys, time

limit=int(sys.argv[1])
call=sys.argv[2:]
p=subprocess.Popen(call,start_new_session=True)
peak=0

def stop(sig=signal.SIGTERM):
    try: os.killpg(p.pid,sig)
    except ProcessLookupError: pass

def interrupt(sig,frame):
    stop(signal.SIGKILL)
    raise SystemExit(128+sig)

signal.signal(signal.SIGTERM,interrupt)
signal.signal(signal.SIGINT,interrupt)
while p.poll() is None:
    rss=0
    for q in Path('/proc').glob('[0-9]*'):
        try:
            fields=(q/'stat').read_text().rpartition(') ')[2].split()
            if fields and int(fields[2])==p.pid:
                with (q/'status').open() as f:
                    rss+=next((int(l.split()[1]) for l in f if l.startswith('VmRSS:')),0)
        except (OSError,ValueError,IndexError):
            pass
    peak=max(peak,rss)
    if rss>limit:
        print(f'RSS watchdog stopped {call[-1]} at {rss} KiB (cap {limit} KiB)',file=sys.stderr,flush=True)
        stop(signal.SIGKILL)
        p.wait()
        sys.exit(99)
    time.sleep(0.2)
rc=p.wait()
print(f'Peak process-group RSS: {peak} KiB',file=sys.stderr,flush=True)
sys.exit(rc if rc>=0 else 128-rc)
