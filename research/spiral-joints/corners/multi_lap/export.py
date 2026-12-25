"""Board file for flips.rs from a layout of collide.py. Usage: python export.py "[('s96',0,30)]" FILE"""
import ast, sys
from collide import Setup
from local import paint
s = Setup(ast.literal_eval(sys.argv[1])); b = paint(s.laps(12))
with open(sys.argv[2], 'w') as f: f.write('%d %d %d\n' % (s.X0, ord('y' if s.turn else 'x'), 700 if s.turn else -800)); f.writelines('%d %d\n' % z for z in b if b[z])
