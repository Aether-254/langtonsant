"""Write LShapedSpiral*.lean (not LShapedSpiralBase.lean) into a directory:  python3 gen.py OUTDIR"""
import sys, os
import fold, shape as sh
from shape import V,ev,lap
OUT=sys.argv[1]
SH={'T':('xxxcxxcx',[4,3,3,0,3,3,0,4],[5,11,1,1,1,1,1,1],5),
    'P':('xcxxcxxcxxcx',[3,0,3,3,0,3,4,0,4,3,0,3],[3]+[1]*11,8)}
STEPS=9000   # steps per kernel check
def body(KEY,DATA,NS):
    if KEY in SH:
        a,b,c,m0=SH[KEY]; ws=sh.mk(a,b,c); B=set(p for p,q in sh.first(ws,12)[0].items() if q)
    else: ws=sh.words(KEY); B=set(sh.board(KEY)); m0=5
    nm=[next(f'K {j}' for j in range(6) if sh.K(j)==c) if len(c)>120 else ('C' if c==sh.C else '(Q ++ C)') for _,_,c in ws]
    (lx,hx,ly,hy),sp=fold.find(ws,m0); W,_=fold.cuts(ws,m0)
    B_=set(B)
    # simulate once for the window
    D=[(0,1),(1,0),(0,-1),(-1,0)]
    def run(B,upto):
        B=set(B); x=y=0;dx,dy=0,1; v=set(); path=[]; snaps=[]
        for k in range(upto):
            snaps.append((k,set(B),x,y,D.index((dx,dy)),len(path)))
            for b in lap(ws,k):
                assert ((x,y) in B)==(b=='L'),(k,len(path)); B^={(x,y)}; path.append((x,y))
                dx,dy=(-dy,dx) if b=='L' else (dy,-dx); x+=dx;y+=dy
        snaps.append((upto,set(B),x,y,D.index((dx,dy)),len(path)))
        return path,snaps
    path,snaps=run(B,2*m0+2)
    ys=[p[1] for p in path]; xs=[p[0] for p in path]; oy=4-min(ys); H=max(ys)+oy+4
    assert min(xs)>-126 and max(xs)<126
    print('x',min(xs),max(xs),'y',min(ys),max(ys),'oy',oy,'H',H,'black',len(B),'steps',len(path),nm,[(a,b) for a,b,_ in ws],'m0',m0,(lx,hx,ly,hy),sp)
    P=[]; w=P.append
    w(f'''import LShapedSpiralBase
/-
Data written by `research/spiral-joints/corners/l-shape-lean/gen.py`.
The boards are not trusted: the kernel checks every one of them.
-/
set_option maxRecDepth 100000
namespace LSpiral.{NS}
open Langton
''')
    cl=sorted(B); nc=0
    for i in range(0,len(cl),70):
        c=cl[i:i+70]; w(f'def cells{nc} : List (Int × Int) :=\n  ['+',\n   '.join(', '.join(f'({a}, {b})' for a,b in c[j:j+10]) for j in range(0,len(c),10))+']'); nc+=1
    w(f'/-- The {len(B)} initially black squares, as (x, y); x grows to the east, y to the north. -/')
    w('def cells : List (Int × Int) :=\n  '+' ++ ('.join(f'cells{i}' for i in range(nc))+')'*(nc-1)+'\n')
    s=''
    for i,(a,b,c) in enumerate(ws):
        s+=('reps '+(f'({a} + k)' if b else str(a)))+' ++ '+('('+nm[i]+' ++ (' if i<len(ws)-1 else nm[i])
    s+='))'*(len(ws)-1)
    w('/-- the turns of lap `k` -/\ndef lap (k : Nat) : List Bool :=\n  '+s.replace(' ++ (reps',' ++\n  (reps')+'\n')
    g=[i for i,(a,b,c) in enumerate(ws) if b]; sl=[]
    for i,(q,(a,md,b)) in enumerate(zip(W,sp)):
        assert md==0
        j=g[i%4]; word=nm[j]; t=j+1; n=0
        while t<len(ws) and not ws[t][1]: word+=f' ++ (reps {ws[t][0]} ++ ('+nm[t]; t+=1; n+=1
        word+='))'*n
        (x,y),(hx_,hy_),(sx,sy),(ux,uy)=q['p'],q['h'],q['s'],q['u']
        sl.append(f'⟨{a}, [], {x}, {y}, {hx_}, {hy_}, {sx}, {sy}⟩')
        sl.append(f'⟨{b}, {word}, {x+a*ux}, {y+a*uy}, {hx_}, {hy_}, {sx+ux}, {sy+uy}⟩')
    w(f'/-- Double lap 0 consists of laps {2*m0} and {2*m0+1}; every growing wall is cut into two halves. -/')
    w('def shape : Shape where\n  segs :=\n    ['+',\n     '.join(sl)+f']\n  lx := {lx}\n  hx := {hx}\n  ly := {ly}\n  hy := {hy}\n  oy := {oy}\n  H := {H}')
    x,y=W[0]['p']; hh=W[0]['h']
    w(f'def p0 : Pos0 := ⟨{x}, {y}, {hh[0]}, {hh[1]}, 4, 4⟩\n')
    sq=lambda x,y:(y+oy)*256+x+128
    def pack():
        N=0
        for z in reversed(cl): N=(N|1<<(sq(*z)+64))^(sq(*z)%65536)
        return N
    def num(N): return f'0x{N:x}'
    w('/-! Boards at the beginning of some laps.  Bit `64 + (y + oy) * 256 + (x + 128)` is square `(x, y)`;\nthe low 64 bits have no meaning. -/')
    N=pack(); w(f'def B0 : Nat :=\n  {num(N)}\n')
    legs=[]; cur=0; st=[(0,)+tuple(snaps[0][2:5])]; 
    cuts=[0]
    for k in range(1,2*m0+1):
        if k==2*m0 or snaps[k+1][5]-snaps[cuts[-1]][5]>STEPS: cuts.append(k)
    cuts.append(2*m0+2)
    for a,b in zip(cuts,cuts[1:]):
        v=0
        for z in path[snaps[a][5]:snaps[b][5]]:
            p=sq(*z); N=(N^(1<<(p+64)))^(p%65536); v=(v|(1<<(p+64)))^(p%65536)
        # check against the real board
        assert N>>64==sum(1<<sq(*z) for z in snaps[b][1])
        w(f'def B{b} : Nat :=\n  {num(N)}\n')
        if b==2*m0+2: w(f'/-- squares visited on laps {2*m0} and {2*m0+1} -/\ndef vis : Nat :=\n  {num(v)}\n')
        p=sq(*snaps[a][2:4]);q=sq(*snaps[b][2:4])
        legs.append((a,b-a,f'B{a} {p} {snaps[a][4]}',f'B{b} {q} {snaps[b][4]}',v))
    w(f'end LSpiral.{NS}')
    open(os.path.join(OUT,DATA),'w').write('\n'.join(P)+'\n')
    # checks
    P=[]; w=P.append
    w(f'''/-! ## The finite checks -/
theorem shape_ok : shape.ok = true := by decide +kernel
theorem shape_closed : closed shape p0 = true := by decide +kernel
theorem cells_in : cells.all (fun z => decide (InW shape z.1 z.2)) = true := by decide +kernel
theorem pack_cells : pack shape cells = B0 := by decide +kernel
theorem cells_count : cells.length = {len(B)} ∧ cells.Nodup :=
  ⟨by decide +kernel, nodup_of_inc (by decide +kernel)⟩
theorem word_eq (m : Nat) : shape.word m = lap ({2*m0} + 2 * m) ++ lap ({2*m0} + 2 * m + 1) := by
  simp only [Shape.word, shape, List.flatMap_cons, List.flatMap_nil, segW, lap, List.append_assoc, List.append_nil]
  rw ['''+',\n    '.join(f'halves (show {sp[i][0]} + m + ({sp[i][2]} + m) = {ws[g[i%4]][0]} + ({2*m0} + 2 * m{" + 1" if i>3 else ""}) by omega)' for i in range(8))+']\n')
    for a,n,f,t,v in legs[:-1]:
        w(f'theorem leg{a} : simW shape (laps lap {a} {n}) {f} 0 (isAt\' {t}) = true := by decide +kernel')
    a,n,f,t,v=legs[-1]
    w(f'theorem leg{a} : simW shape (laps lap {a} {n}) {f} 0 (isAtV {t} vis) = true := by decide +kernel')
    for i in range(8): w(f'theorem col{i} : chkC shape B{2*m0} B{2*m0+2} vis (33 * {i}) 33 = true := by decide +kernel')
    w(f'theorem cols : ∀ i, i < 8 → chkC shape B{2*m0} B{2*m0+2} vis (33 * i) 33 = true')
    for i in range(8): w(f'  | {i}, _ => col{i}')
    w('  | n + 8, h => absurd h (by omega)')
    def tr(l): return f'(Go.of_sim leg{l[0]})' if len(l)==1 else f'((Go.of_sim leg{l[0]}).trans {tr(l[1:])})'
    L=legs[:-1]
    sm=lambda l: str(l[0]) if len(l)==1 else f'{l[0]} + ({sm(l[1:])})'
    w(f'theorem before : Go shape (laps lap 0 {2*m0}) {legs[0][2]} {legs[-1][2]} := by')
    w(f'  rw [show {2*m0} = {sm([l[1] for l in L])} from rfl'+', laps_add'*(len(L)-1)+']')
    w(f'  exact {tr([l[0] for l in L])}')
    w(f'''
/-- the ant starts at (0, 0) facing north -/
def start : State := {{ black := fun a c => cells.contains (a, c), x := 0, y := 0, dx := 0, dy := 1 }}
theorem rel0 : Rel shape {legs[0][2]} start :=
  ⟨fun a c => by rw [← pack_cells]; exact pack_spec cells cells_in a c, by decide, by decide, by decide, by decide, by decide⟩
/-- On every lap `k = 0, 1, 2, ...` the ant makes exactly the turns `lap k`. -/
theorem all_laps (k : Nat) : foll (lap k) (run (time lap k) start) :=
  follows shape_ok shape_closed word_eq rel0 before (by decide) (Leg.of_sim leg{2*m0}) cols k
/-- the turn made at time `t`: `true` is left (black square), `false` is right (white square) -/
def turn (t : Nat) : Bool := turnOf start t
/-- For no period `P > 0` does the sequence of turns ever become periodic. -/
theorem never_periodic (P : Nat) (hP : 0 < P) : ¬ ∃ N, ∀ t, N ≤ t → turn (t + P) = turn t :=
  spiral_not_periodic all_laps {ws[0][0]} ({nm[0]}) (by decide +kernel) (fun _ => ⟨_, rfl⟩) P hP

/-! ## The same in the model of `LangtonsAnt` -/
/-- the same start: black squares `cells`, the ant at the origin facing north -/
def lStart : LangtonsAnt.State := {{ board := fun p => cells.contains p, pos := (0, 0), dir := .north }}
theorem lStart_finite : LangtonsAnt.FiniteSupport lStart.board := ⟨cells, fun _ h => List.contains_iff_mem.mp h⟩
/-- From this start the ant never enters a highway of any positive period or any drift. -/
theorem no_highway {{t P : Nat}} {{v : LangtonsAnt.Point}} (hP : 0 < P) : ¬ LangtonsAnt.HighwayFrom lStart t P v := by
  intro h
  have hs : LangtonsAnt.SameState lStart start := ⟨fun _ _ => rfl, rfl, rfl⟩
  refine never_periodic P hP ⟨t, fun n hn => ?_⟩
  have := h.read_periodic hn
  simp only [LangtonsAnt.readColor] at this
  rw [(hs.run _).read, (hs.run _).read] at this
  exact this
''')
    return '\n'.join(P)

hd=lambda imp,ns,doc:f'''import {imp}
import HighwayCounterexample
/-
{doc}
Core library only, no `native_decide`.
-/
set_option maxRecDepth 100000
set_option Elab.async false -- one kernel check at a time, to bound the memory
namespace LSpiral.{ns}
open Langton

'''
docL='''A finite start whose spiral has an L-shaped outline, with one concave corner, for ever.

The start (`cells`, 703 black squares, `boards/B27.txt`) gives on lap `k = 0, 1, 2, ...` exactly the turns

  lap k = V^(1+k) K3  V^(8+k) K4  V^(4+k) K3  V^(1+k) K3  V^2 C V^2 K3.

`K3`, `K4` are convex corners (left turns), `C` is the 27-step concave corner (a right turn).
Four walls grow by one `V` per lap; the two walls of the notch always have the length `V^2`.
Main results: `all_laps`, `outline`, `never_periodic`, `no_highway`.'''
docT='''A finite start whose spiral has a T-shaped outline, with two concave corners, for ever.

The start (`cells`, 855 black squares) gives on lap `k = 0, 1, 2, ...` exactly the turns `lap k`
(see `LShapedSpiralTData`): four growing walls, and two notches `V C V` of constant size.
Main results: `all_laps`, `turns`, `never_periodic`, `no_highway`.'''
docP='''A finite start whose spiral has the outline of a plus sign, with four concave corners, for ever.

The start (`cells`, 1025 black squares) gives on lap `k = 0, 1, 2, ...` exactly the turns `lap k`
(see `LShapedSpiralPlusData`): four growing walls, and four notches `V C V` of constant size.
Main results: `all_laps`, `turns`, `never_periodic`, `no_highway`.'''
turns='''/-! ## The outline -/
/-- the corners `K 3`, `K 4` turn the heading to the left, the corner `C` turns it to the right -/
theorem turns : ((fin (K 3) 0 0 0 1).2.2 = (-1, 0) ∧ (fin (K 4) 0 0 0 1).2.2 = (-1, 0) ∧ (fin C 0 0 0 1).2.2 = (1, 0)) := by
  decide +kernel
'''

data=lambda k,f,ns,doc,extra:(lambda b:open(os.path.join(OUT,f+'.lean'),'w').write(hd(f+'Data',ns,doc)
    +b[:b.index("/-! ## The same in the model")]+extra+b[b.index("/-! ## The same in the model"):]+f"end LSpiral.{ns}\n"))(body(k,f+'Data.lean',ns))
outline=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'outline_L.txt')).read()
data('B27','LShapedSpiral','L27',docL,outline)
data('T','LShapedSpiralT','T',docT,turns+'\n')
data('P','LShapedSpiralPlus','Plus',docP,turns+'\n')
