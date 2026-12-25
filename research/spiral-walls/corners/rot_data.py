"""The six walls: rows from the outside in, steady word and an entry pose (x mod P, y, heading 0=N 1=E 2=S 3=W) in the
coordinates of wallinfo.py; patch = one square, relative to the ant, that differs from the clean wall at that moment."""
T48 = ("XX.. ..XX X..X XX.. " + "XX.. X..X .XX. ..XX ..XX .XX. X..X XX.. " * 3).split()
def w(west, rows, word, pose, L, s, r, patch=None): return dict(west=west, rows=rows, word=word, pose=pose, L=L, P=len(rows[0]), s=s, r=r, patch=patch)
W = {
 "V": w(True, ["XX..", "XXXX", "XX.."], "LLLLRLRRRRLLLLRLRRRRLRLLLLRRRRLR", (0, -1, 3), 4, 2, 2),
 "24": w(True, ["XX..", "....", "..XX"], "LRRLRRRRLRRRRLLLLRLLLLRL", (1, 0, 3), 4, 1, 1),
 "48": w(True, T48, "RRRRLRRLRRLRRLLRRRRLLRRLLLLRRLLRLRRRRLRRRRLLLLRL", (1, 1, 2), 4, 2, 4),
 "line": w(True, ["X"], "RLRRRRLRRRRLLLLRLLLL", (0, 1, 3), 2, 1, 3, (0, 1)),
 "three": w(True, ["X", "X", "X"], "LLLLRLLLLRRRRLRRRRLR", (0, -1, 3), 2, 1, 1, (1, 1)),
 "right": w(False, ["X"], "LLRR", (0, 0, 2), 2, 1, 1),
}
