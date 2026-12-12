"""Optional witness regeneration. The proof itself checks closure, not this script."""
def masks(p):
    entries = {0}
    todo = [0]
    while todo:
        mask = todo.pop()
        for x in range(p, 6, 2):
            m, y, dx, dy = mask, 0, 0, 1
            for _ in range(100):
                if y < 0:
                    if m not in entries:
                        entries.add(m)
                        todo.append(m)
                    break
                assert y < 5
                if not 0 <= x < 6+y:
                    break
                bit = 1 << (16*y+x)
                dx, dy = (dy, -dx) if m & bit else (-dy, dx)
                m ^= bit
                x, y = x+dx, y+dy
            else:
                raise ValueError("exhausted 100 steps")
    return sorted(entries)


for p in (0, 1):
    ms = masks(p)
    print(f'def masks{p} : List Nat := [')
    print(',\n'.join('  ' + ', '.join(map(hex,ms[i:i+5])) for i in range(0,len(ms),5)) + ']\n')
    print('set_option maxHeartbeats 20000000 in')
    print('set_option maxRecDepth 4096 in')
    print(f'theorem cert{p} : closed {list(range(p,6,2))} masks{p} = true := by decide +kernel\n')
