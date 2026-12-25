"""Control for runs without --all: merging equal states must not lose the existence of a word, also with --rows, --bound
and --stage.  Drift (3,-3), any periodic background.  usage: python3 check_merge.py PATH/strip   (about half a minute)"""
import subprocess, sys
def run(P, *o):
    r = subprocess.run([sys.argv[1], '3', '-3', str(P), '--free', *map(str, o)], capture_output=True, text=True).stdout
    assert 'COMPLETE' in r, (P, o, r[-200:])
    return r
def rows(w):
    for h0 in range(4):
        x = y = 0; h = h0; s = set()
        for c in w: s.add(x + y); h = (h + (3 if c == '1' else 1)) % 4; x += (0, 1, 0, -1)[h]; y += (1, 0, -1, 0)[h]
        if (x, y) == (3, -3): return max(s) - min(s) + 1
cases = lost = 0
for P in (22, 26, 30, 34):
    top = max(rows(l.split()[1]) for l in run(P, '--list').split('\n') if l.startswith('CYC'))
    for L in range(3, min(14, top + 3)):
        found = 'WORD P=' in run(P, '--rows', L, '--bound', P * 6 // 10, '--stage', 8, '--stage', 11); cases += 1
        if found != (top >= L): lost += 1; print('WRONG', P, L)
print('cases', cases, 'wrong', lost)
