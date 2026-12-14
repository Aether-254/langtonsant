#!/usr/bin/env python3
"""Propose a FIFO witness by simulation; Lean checks the fixed result."""
colors=set()
x=y=d=0
positions=[(x,y)]
dirs=[(0,1),(1,0),(0,-1),(-1,0)]
for _ in range(50000):
    p=(x,y)
    if p in colors:
        colors.remove(p); d=(d-1)%4
    else:
        colors.add(p); d=(d+1)%4
    a,b=dirs[d]; x+=a; y+=b
    positions.append((x,y))
dx=x-positions[-105][0]; dy=y-positions[-105][1]
if dx<0:
    positions=[(-a,-b) for a,b in positions]; dx,dy=-dx,-dy
assert dx>0
for X in range(180,188):
    arrivals=[j for j in range(1,len(positions))
        if positions[j-1][0]==X-1 and positions[j][0]==X]
    if not arrivals: continue
    y0=positions[arrivals[0]][1]
    rows=[positions[j][1]-y0 for j in arrivals[1:]]
    print(X,dx,dy,len(rows),rows)
