# Faithful re-implementation of a296_evOd / toBlock / prefBlock / MatchAt (A219) / cutFreeBelowDec
def evod(bits):
    ev=bits[0::2]; od=bits[1::2]
    return ev,od
def cnt(l): return sum(1 for x in l if x)
def ones(r): return cnt(r[0])+cnt(r[1])
def sgn(r): return cnt(r[1])-cnt(r[0])
def pref(r,k): return (r[0][:k], r[1][:k])
def width_of(r): return (len(r[0]),len(r[1]))
def matchAt(M,B0,B1,B2,B3):
    for B in (B0,B1,B2,B3):
        if width_of(B)!=(M,M): return False
    return (ones(B0)==M+sgn(B3) and ones(B1)==M+sgn(B2)
            and ones(B2)==M-sgn(B0) and ones(B3)==M-sgn(B1))
def prefixMatched(k,bits):
    p=evod(bits); B0=(pref(p,k)); return matchAt(k,B0,B0,B0,B0)
def cutFreeBelow(n,bits):
    for k in range(1,n):
        if prefixMatched(k,bits): return False
    return True
def cutFreeList(n,L):
    out=[]
    for m in range(1<<L):
        bits=[bool((m>>i)&1) for i in range(L)]   # index 0 = lowest bit; order irrelevant to counts
        if cutFreeBelow(n,bits): out.append(tuple(bits))
    return out
claim={6:48,7:96,8:172,9:344,10:688,11:1376,12:2752,13:5504,14:11008,15:22016,16:44032}
print("L  |cutFree|  claim  match")
ok=True
for L in range(6,17):
    c=cutFreeList(5,L); m=(len(c)==claim[L]); ok &= m
    print(f"{L:2d}  {len(c):6d}  {claim[L]:6d}  {m}")
print("TABLE_MATCH=",ok)
# crux: push-invariance and 2-extension counting
for L in range(6,16):
    S=set(cutFreeList(5,L)); 
    kept_all=all(cutFreeBelow(5,list(w)+[b]) for w in S for b in (False,True))
    # every cut-free word of length L+1 has a cut-free prefix
    pref_ok=all(tuple(list(w)[:-1]) in S for w in cutFreeList(5,L+1))
    print(f"L={L:2d} push_preserves={kept_all}  every(L+1)-word_has_cutfree_prefix={pref_ok}  |cutFree L|={len(S)} -> |cutFree L+1|={len(cutFreeList(5,L+1))}")
