"""Write MovingJointFiniteData.lean and the checks of MovingJointFinite.lean:  python3 gen.py OUTDIR
Lap k of the spiral, k = 0, 1, 2, ...:
  V^(A + 2*(k//2)) M_(k%2) V^E K(j0)   V^(B+k) K(j1)   V^(C+k) K(j2)   V^(D+k) K(j3)"""
import os, sys
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(H, '..', 'corners', 'l-shape-lean'))
import fold
from shape import V, ev, K
M = open(os.path.join(H, '..', 'corners', 'multi_lap', 'mover_words.txt')).read().split()
A, E, B, C, D, JS = 0, 6, 1, 5, 1, (3, 3, 6, 3)
m0, STEPS, NS = 7, 9000, 'MovingJointFinite'


def walls(k):   # the four growing walls: number of V, then the word up to the next growing wall
    return [(A + 2 * (k // 2), M[k % 2] + V * E + K(JS[0])), (B + k, K(JS[1])), (C + k, K(JS[2])), (D + k, K(JS[3]))]


def lap(k): return ''.join(V * n + w for n, w in walls(k))


def start(n):   # colour of every square before its first visit
    col, first, x, y, dx, dy, new = {}, {}, 0, 0, 0, 1, 0
    for k in range(n):
        e, (x, y, dx, dy) = ev(lap(k), x, y, dx, dy); new = 0
        for a, b, c in e:
            assert col.get((a, b)) != c, 'not a path of the ant'
            if (a, b) not in col: first[a, b] = c; new += c
            col[a, b] = c
    assert new == 0
    return {z for z, c in first.items() if c}


def setup():   # double lap m0: position, shift per double lap, unit, events of the word
    x, y, dx, dy = 0, 0, 0, 1
    for k in range(2 * m0): _, (x, y, dx, dy) = ev(lap(k), x, y, dx, dy)
    p, s, out = (x, y, dx, dy), (4, 4), []
    for k in (2 * m0, 2 * m0 + 1):
        for N, w in walls(k):
            x, y, hx, hy = p; u = (-4 * hy, 4 * hx)
            e, p = ev(w, x + N * u[0], y + N * u[1], hx, hy); s2 = (s[0] + 2 * u[0], s[1] + 2 * u[1])
            out.append(dict(N=N, p=(x, y), h=(hx, hy), s=s, u=u, e=e, s2=s2)); s = s2
    assert s == (4, 4)
    return out, p, s


if __name__ == '__main__':
    OUT = sys.argv[1]
    fold.setup = lambda *_: setup()
    (lx, hx, ly, hy), sp = fold.find(None, None); W, _ = fold.cuts(None, None)
    B0 = start(2 * m0 + 2); DIR = [(0, 1), (1, 0), (0, -1), (-1, 0)]
    B_, x, y, dx, dy, path, snaps = set(B0), 0, 0, 0, 1, [], []
    for k in range(2 * m0 + 3):
        snaps.append((k, set(B_), x, y, DIR.index((dx, dy)), len(path)))
        if k == 2 * m0 + 2: break
        for b in lap(k):
            assert ((x, y) in B_) == (b == 'L'); B_ ^= {(x, y)}; path.append((x, y))
            dx, dy = (-dy, dx) if b == 'L' else (dy, -dx); x += dx; y += dy
    xs = [p[0] for p in path]; ys = [p[1] for p in path]; oy = 4 - min(ys); HH = max(ys) + oy + 4
    assert min(xs) > -126 and max(xs) < 126
    print('x', min(xs), max(xs), 'y', min(ys), max(ys), 'black', len(B0), 'steps', len(path), (lx, hx, ly, hy), sp)
    P = []; w = P.append
    w('import LShapedSpiralBase\nimport MovingJoint\n/-\nData written by `research/spiral-joints/moving-joint-lean/gen.py`.\n'
      'The boards are not trusted: the kernel checks every one of them.\n-/\nset_option maxRecDepth 100000\n'
      f'namespace {NS}\nopen Langton LSpiral\n')
    cl = sorted(B0); nc = 0
    for i in range(0, len(cl), 70):
        c = cl[i:i + 70]; w(f'def cells{nc} : List (Int × Int) :=\n  [' + ',\n   '.join(', '.join(f'({a}, {b})' for a, b in c[j:j + 10]) for j in range(0, len(c), 10)) + ']'); nc += 1
    w(f'/-- The {len(B0)} initially black squares, as (x, y); x grows to the east, y to the north. -/')
    w('def cells : List (Int × Int) :=\n  ' + ' ++ ('.join(f'cells{i}' for i in range(nc)) + ')' * (nc - 1) + '\n')
    w('/-- the joint and all that follows it on the first wall: `E` clean periods and a convex corner -/')
    w(f'def after (e : Bool) : List Bool := MovingJoint.Mj e ++ (reps {E} ++ K {JS[0]})')
    w('/-- the turns of lap `k`: the joint `M0` (`k` even) or `M1` (`k` odd) in the first of four growing walls -/')
    w(f'def lap (k : Nat) : List Bool :=\n  reps ({A} + 2 * (k / 2)) ++ (after (decide (k % 2 = 1)) ++\n  (reps ({B} + k) ++ (K {JS[1]} ++\n  (reps ({C} + k) ++ (K {JS[2]} ++\n  (reps ({D} + k) ++ K {JS[3]}))))))\n')
    sl = []
    for i, (q, (a, md, b)) in enumerate(zip(W, sp)):
        assert md == 0
        word = ('after ' + ('true' if i // 4 else 'false')) if i % 4 == 0 else f'K {JS[i % 4]}'
        (x, y), (hx_, hy_), (sx, sy), (ux, uy) = q['p'], q['h'], q['s'], q['u']
        sl.append(f'⟨{a}, [], {x}, {y}, {hx_}, {hy_}, {sx}, {sy}⟩')
        sl.append(f'⟨{b}, {word}, {x + a * ux}, {y + a * uy}, {hx_}, {hy_}, {sx + ux}, {sy + uy}⟩')
    w(f'/-- Double lap 0 consists of laps {2 * m0} and {2 * m0 + 1}; every growing wall is cut into two halves. -/')
    w('def shape : Shape where\n  segs :=\n    [' + ',\n     '.join(sl) + f']\n  lx := {lx}\n  hx := {hx}\n  ly := {ly}\n  hy := {hy}\n  oy := {oy}\n  H := {HH}')
    x, y = W[0]['p']; hh = W[0]['h']; w(f'def p0 : Pos0 := ⟨{x}, {y}, {hh[0]}, {hh[1]}, 4, 4⟩\n')
    sq = lambda x, y: (y + oy) * 256 + x + 128
    N = 0
    for z in reversed(cl): N = (N | 1 << (sq(*z) + 64)) ^ (sq(*z) % 65536)
    w('/-! Boards at the beginning of some laps.  Bit `64 + (y + oy) * 256 + (x + 128)` is square `(x, y)`;\nthe low 64 bits have no meaning. -/')
    w(f'def B0 : Nat :=\n  0x{N:x}\n')
    legs = []; cuts = [0]
    for k in range(1, 2 * m0 + 1):
        if k == 2 * m0 or snaps[k + 1][5] - snaps[cuts[-1]][5] > STEPS: cuts.append(k)
    cuts.append(2 * m0 + 2)
    for a, b in zip(cuts, cuts[1:]):
        v = 0
        for z in path[snaps[a][5]:snaps[b][5]]:
            p = sq(*z); N = (N ^ (1 << (p + 64))) ^ (p % 65536); v = (v | (1 << (p + 64))) ^ (p % 65536)
        assert N >> 64 == sum(1 << sq(*z) for z in snaps[b][1])
        w(f'def B{b} : Nat :=\n  0x{N:x}\n')
        if b == 2 * m0 + 2: w(f'/-- squares visited on laps {2 * m0} and {2 * m0 + 1} -/\ndef vis : Nat :=\n  0x{v:x}\n')
        p = sq(*snaps[a][2:4]); q = sq(*snaps[b][2:4])
        legs.append((a, b - a, f'B{a} {p} {snaps[a][4]}', f'B{b} {q} {snaps[b][4]}'))
    w(f'end {NS}')
    open(os.path.join(OUT, 'MovingJointFiniteData.lean'), 'w').write('\n'.join(P) + '\n')
    P = []; w = P.append; k0 = 2 * m0
    w(f'''/-! ## The finite checks (this part is written by `gen.py`) -/
theorem shape_ok : shape.ok = true := by decide +kernel
theorem shape_closed : closed shape p0 = true := by decide +kernel
theorem cells_in : cells.all (fun z => decide (InW shape z.1 z.2)) = true := by decide +kernel
theorem pack_cells : pack shape cells = B0 := by decide +kernel
theorem cells_count : cells.length = {len(B0)} ∧ cells.Nodup :=
  ⟨by decide +kernel, nodup_of_inc (by decide +kernel)⟩
theorem word_eq (m : Nat) : shape.word m = lap ({k0} + 2 * m) ++ lap ({k0} + 2 * m + 1) := by
  have o0 : decide (({k0} + 2 * m) % 2 = 1) = false := decide_eq_false (by omega)
  have o1 : decide (({k0} + 2 * m + 1) % 2 = 1) = true := decide_eq_true (by omega)
  rw [lap, lap, o0, o1]
  simp only [Shape.word, shape, List.flatMap_cons, List.flatMap_nil, segW, List.append_assoc, List.append_nil]
  rw [''' + ',\n    '.join('halves (show %d + m + (%d + m) = %s by omega)' % (sp[i][0], sp[i][2],
        [f'{A} + 2 * ((%s) / 2)', f'{B} + (%s)', f'{C} + (%s)', f'{D} + (%s)'][i % 4] % (f'{k0} + 2 * m' + (' + 1' if i > 3 else ''))) for i in range(8)) + ']\n')
    for i, (a, n, f, t) in enumerate(legs):
        z = f"isAtV {t} vis" if i == len(legs) - 1 else f"isAt' {t}"
        w(f'theorem leg{a} : simW shape (laps lap {a} {n}) {f} 0 ({z}) = true := by decide +kernel')
    for i in range(8): w(f'theorem col{i} : chkC shape B{k0} B{k0 + 2} vis (33 * {i}) 33 = true := by decide +kernel')
    w(f'theorem cols : ∀ i, i < 8 → chkC shape B{k0} B{k0 + 2} vis (33 * i) 33 = true')
    for i in range(8): w(f'  | {i}, _ => col{i}')
    w('  | n + 8, h => absurd h (by omega)')
    L = legs[:-1]
    tr = lambda l: f'(Go.of_sim leg{l[0][0]})' if len(l) == 1 else f'((Go.of_sim leg{l[0][0]}).trans {tr(l[1:])})'
    sm = lambda l: str(l[0][1]) if len(l) == 1 else f'{l[0][1]} + ({sm(l[1:])})'
    w(f'theorem before : Go shape (laps lap 0 {k0}) {legs[0][2]} {legs[-1][2]} := by')
    if len(L) > 1: w(f'  rw [show {k0} = {sm(L)} from rfl' + ', laps_add' * (len(L) - 1) + ']')
    w(f'  exact {tr(L)}')
    w(f'''
/-- the ant starts at (0, 0) facing north -/
def start : State := {{ black := fun a c => cells.contains (a, c), x := 0, y := 0, dx := 0, dy := 1 }}
theorem rel0 : Rel shape {legs[0][2]} start :=
  ⟨fun a c => by rw [← pack_cells]; exact pack_spec cells cells_in a c, by decide, by decide, by decide, by decide, by decide⟩
/-- On every lap `k = 0, 1, 2, ...` the ant makes exactly the turns `lap k`. -/
theorem all_laps (k : Nat) : foll (lap k) (run (LSpiral.time lap k) start) :=
  follows shape_ok shape_closed word_eq rel0 before (by decide) (LSpiral.Leg.of_sim leg{k0}) cols k''')
    open(os.path.join(OUT, 'checks.part'), 'w').write('\n'.join(P) + '\n')
    rows = [''.join('X' if (x, y) in B0 else '.' for x in range(min(a for a, _ in B0 | {(0, 0)}), max(a for a, _ in B0) + 1)).rstrip('.')
            for y in range(max(b for _, b in B0), min(b for _, b in B0) - 1, -1)]
    open(os.path.join(OUT, 'start.txt'), 'w').write(f'{max(b for _, b in B0)} {-min(a for a, _ in B0)} 0\n' + '\n'.join(rows) + '\n')
