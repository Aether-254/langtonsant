from collections import Counter

def explore(catalog, limit):
    states = [((),1,0,0,1,0)]
    results = set()
    peak = 0
    steps = 0
    while states:
        b, k, x, y, d, t = states.pop()
        while x >= 0:
            assert t < 200 and x < 8
            peak = max(peak, x)
            steps += 1
            if (x,y) not in b:
                for sk in range(1,limit-k+1):
                    for bb in catalog[sk]:
                        for bx,by in bb:
                            if x != bx or (y-by)%2:
                                continue
                            other = tuple((xx,yy+y-by) for xx,yy in bb)
                            if not any(v in b for v in other):
                                states.append((other+b,k+sk,x,y,d,t))
            c = (x,y) in b
            d = (d + (-1 if c else 1)) % 4
            b = tuple(v for v in b if v != (x,y)) if c else ((x,y),)+b
            y += (d==0)-(d==2)
            x += (d==1)-(d==3)
            t += 1
        if k == limit:
            results.add(b)
    return sorted(results), peak, steps

def roster():
    catalog = {}
    for k in range(1,6):
        catalog[k], _, _ = explore(catalog,k)
    return catalog

def mask(b):
    return sum(1 << (8*(10+y)+x) for x,y in b)

def source():
    print("def catalog : Pool")
    for k,ms in roster().items():
        masks = sorted({mask(b) for b in ms})
        print("  |",k,"=> [")
        print(",\n".join("      "+hex(x) for x in masks)+"]")
    print("  | _ => []")

if __name__ == "__main__":
    source()
