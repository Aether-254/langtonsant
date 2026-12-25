"""The two lap words (476 and 556 turns) of the moving step, regenerated from L_594.txt plus three flips.
Usage: python step_words.py PATH/L_594.txt > step_words.txt   (board: github.com/SyntaxDavi/langtons-ant-spirals, CC BY 4.0)"""
import sys
V = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; D = [(0, 1), (1, 0), (0, -1), (-1, 0)]
L = open(sys.argv[1]).read().split('\n'); r, c, h = map(int, L[0].split())
g = {(j, -i): 1 for i, l in enumerate(L[1:]) for j, ch in enumerate(l) if ch == 'X'}; x, y = c, -r; w = []
for t in range(600000):
    if t == 200000:
        for q in ((-40, 40), (-41, 41), (-30, 42)): g[q] = g.get(q, 0) ^ 1
    v = g.get((x, y), 0); w.append('RL'[v]); g[x, y] = v ^ 1; h = (h + (3 if v else 1)) % 4; x += D[h][0]; y += D[h][1]
w = ''.join(w); i = 400000; out = {}
while True:
    i = w.find(V * 3, i)
    if i < 0: break
    j = i
    while w[j:j + 32] == V: j += 32
    k = w.find(V * 3, j)
    if k < 0: break
    if k - j in (476, 556): out[k - j] = w[j:k]
    i = k
for n in sorted(out): print(out[n])
