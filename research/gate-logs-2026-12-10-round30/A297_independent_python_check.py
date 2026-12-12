from itertools import product

def evOd(bits):
    ev=[];od=[]
    for i,b in enumerate(bits):
        (ev if i%2==0 else od).append(b)
    return ev,od

def ones(r): return sum(r[0])+sum(r[1])
def sgn(r): return sum(r[1])-sum(r[0])
def zeros(r): return (len(r[0])-sum(r[0]))+(len(r[1])-sum(r[1]))
def oA(r): return (r[0],[not b for b in r[1]])
def eA(r): return ([not b for b in r[0]], r[1])
class R(tuple):
    @property
    def ones(self): return ones(self)
    @property
    def sgn(self): return sgn(self)
    @property
    def zeros(self): return zeros(self)
    @property
    def oA(self): return R(oA(self))
    @property
    def eA(self): return R(eA(self))

def Width(M,r): return len(r[0])==M and len(r[1])==M
def MatchAt(M,B0,B1,B2,B3):
    return (Width(M,B0) and Width(M,B1) and Width(M,B2) and Width(M,B3)
            and B0.ones==M+B3.sgn and B1.ones==M+B2.sgn
            and B2.ones==M-B0.sgn and B3.ones==M-B1.sgn)
def pref(r,k): return R((r[0][:k], r[1][:k]))
def prefBlock(B,k): return tuple(pref(x,k) for x in B)

def cutFreeBelow(n,B):
    for k in range(1,n):
        if MatchAt(k,*prefBlock(B,k)): return False
    return True

def count(n,L):
    c=0; words=[]
    for bits in product([False,True],repeat=L):
        ev,od=evOd(list(bits))
        r=R((ev,od)); B=(r,r,r,r)
        if cutFreeBelow(n,B): c+=1; words.append(bits)
    return c

for L in (6,8,10):
    print("L=",L,"count=",count(5,L),"of",2**L)
