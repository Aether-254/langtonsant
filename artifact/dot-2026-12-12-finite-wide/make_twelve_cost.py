#!/usr/bin/env python3
"""Generate independent Lean price certificates for a span-twelve roster.

These files import the original lookup and checker; costs and peak hints
are never trusted. Fast mode pays only displacement across projected cuts.
Tight mode checks a shorter clearance for each replay as well.
"""
import argparse
from pathlib import Path
from make_twelve import HEAD, SIZE, emit, tree, pack, adjacent

PATTERN = (1626, 1360, 1776, 1440, 1920, 1536)


def seed(z, x, h):
    if h not in (2, 4):
        return False
    z >>= 13*(x-1) + h-2
    for value in PATTERN:
        if z & 2047 != value:
            return False
        z >>= 13
    while z:
        if z & 2047:
            return False
        z >>= 13
    return True


def peak(z, h, fuel):
    x, east, price = 1, True, 1
    for _ in range(fuel):
        if not 0 <= h <= 12 or x == 0 or (east and seed(z,x,h)):
            break
        price = max(price,x+1)
        i = 13*(x-1)+h
        up = ((z >> i) & 1) == east
        h += 1 if up else -1
        if not 0 <= h <= 12:
            break
        j = 13*(x-1)+h
        east = ((z >> j) & 1) != up
        z ^= (1 << i) | (1 << j)
        v = 1 if east else -1
        x += v
        h += v
    return price


def prices(path, fuel, tight):
    rankmask = sum(2730 << (13*i) for i in range(10))
    ranks, edges, cost = [], [], []
    with path.open('rb') as f:
        while (hdr := f.read(HEAD.size)):
            row = HEAD.unpack(hdr)
            z = sum(c << (13*i) for i,c in enumerate(row[:32]))
            ranks.append(z ^ rankmask)
            adj, price = [], int(tight)
            for j in range(32,50,3):
                dest,kind,arg = row[j:j+3]
                if tight and kind >= 2:
                    price = max(price,peak(z,2+2*((j-32)//3),fuel))
                if kind in (5,6):
                    adj.append((dest,arg+1 if kind==6 else 0))
            edges.append(adj)
            cost.append(price)
            for _ in range(7):
                n, = SIZE.unpack(f.read(2))
                f.seek(n*2,1)
    maxlocal = max(cost)
    for i in sorted(range(len(ranks)),key=ranks.__getitem__,reverse=True):
        for j,d in edges[i]:
            if not j or ranks[j] <= ranks[i]:
                raise ValueError("expected a higher-ranked nonzero continuation")
            cost[i] = max(cost[i],cost[j]+d)
    print(f"rows={len(cost)} maxLocal={maxlocal} maxPrice={max(cost)} initialPrice={cost[0]}")
    return cost


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--budget",type=int,default=217)
    ap.add_argument("--tight",action="store_true")
    ap.add_argument("--size",type=int,default=256)
    ap.add_argument("--piece",type=int,default=16)
    ap.add_argument("--block",type=int,default=1024)
    ap.add_argument("--bench",type=int)
    args = ap.parse_args()
    if min(args.size,args.piece,args.block,args.budget) <= 0:
        ap.error("positive sizes required")
    cost = prices(args.input,args.budget,args.tight)
    out = args.output
    out.mkdir(parents=True,exist_ok=True)
    cap = cost[0] + (0 if args.tight else args.budget+1)
    verify = args.bench or len(cost)
    if verify > len(cost) or verify <= 0:
        ap.error("invalid benchmark count")
    w=args.block
    slots=[pack(cost[i:i+w]) for i in range(0,len(cost),w)]
    get=tree(0,len(slots),lambda i:f"cost{i:04d}")
    defs="\n".join(f"def cost{i:04d} : Slot := {s}" for i,s in enumerate(slots))
    test="rawCostCheck width budget lookupTable" if args.tight else "costCheck target"
    defs+=f"""
def getCost (j : Nat) : Slot := {get}
def cost (i : Nat) : Nat := (getCost (i/{w})).get (i%{w})
def checkCost := {test} cost
"""
    checker="TwelveRawCost" if args.tight else "TwelvePassage"
    emit(out,"TwelveCostLookup",["TwelveDataLookup",checker],defs)
    modules=[]
    for j,start in enumerate(range(0,verify,args.size)):
        stop=min(start+args.size,verify)
        proofs=[]
        pieces=[]
        for i in range(start,stop,args.piece):
            count=min(args.piece,stop-i)
            name=f"vCost{j:05d}_{len(pieces):03d}"
            pieces.append(name)
            proofs.append(f"""private theorem {name} : Span checkCost {i} {i+count} :=
  Span.of_scan (count := {count}) (by decide +kernel)
""")
        proofs.append(f"""theorem spanCost{j:05d} : Span checkCost {start} {stop} :=
  {adjacent(pieces)}
""")
        mod=f"TwelveCostChunk{j:05d}"
        emit(out,mod,["TwelveCostLookup"],"\n".join(proofs))
        modules.append(mod)
    if not args.bench:
        limbs=[f"spanCost{j:05d}" for j in range(len(modules))]
        body=f"""theorem allCost : Span checkCost 0 size :=
  {adjacent(limbs)}

"""
        rate="rated_of_raw allRows allCost" if args.tight else "rated_of_fuel allRows allCost"
        body+=f"""theorem embedded_before {{s : State}} {{X B : Int}} {{N : Nat}}
    (hwest : s.pos.1 < X-4) (fresh : ∀ p : Point, X-4 ≤ p.1 → s.board p=false)
    (axis : (B+1)%2=axisParity s)
    (band : ∀ i, i≤N → X-5 ≤ (run s i).pos.1 → (run s i).pos.1 ≤ X+{cap} →
      B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+12)
    (reach : X+{cap} ≤ (run s N).pos.1) :
    ∃ j, j ≤ N ∧ Subband.Embedded 13 B (run s j) := by
  have h := {rate}
  exact h.embedded_before (by decide) (by decide +kernel) (by decide +kernel)
    hwest fresh axis band reach

#print axioms embedded_before
"""
        emit(out,"TwelveCostFinal",modules+["TwelveDataFinal"],body)
    print(f"chunks={len(modules)} cap={cap}")


if __name__ == "__main__":
    main()

