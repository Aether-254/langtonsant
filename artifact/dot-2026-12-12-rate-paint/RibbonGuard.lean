import RibbonPaint

/-!
# A finite guard drawn solely from the next known read prefix

The old coordinates corresponding to a normalized next site
(−1−v,−i) are (e−i,v) in a positive chart, (e+i,v)
in a negative one. Out-of-chart negative cells impose no test.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

def point (b : Batch) (x m e i v : Nat) (c : Bool) : Nat :=
  bif b.pos then
    bif Nat.ble i e then select b x m (Nat.sub e i) v c else m
  else select b x m (Nat.add e i) v c

def ten (b : Batch) (x m e : Nat) : Nat :=
  let req := point b x m e
  Nat.land (Nat.land (req 1 0 false) (req 0 0 true))
    (Nat.land (req 0 1 true) (req 1 1 true))

def usual (b : Batch) (x m e : Nat) : Nat :=
  let req := point b x m e
  Nat.land (Nat.land (req 1 0 false) (req 0 0 true))
    (Nat.land (Nat.land (req 0 1 true) (req 1 1 false)) (Nat.land (req 1 2 false) (req 0 2 false)))

def rival (b : Batch) (x m e : Nat) : Nat :=
  let req := point b x m e
  Nat.land (Nat.land (req 1 0 true) (req 2 0 true))
    (Nat.land (req 3 0 false) (req 0 0 false))

def passes (b : Batch) (x m e : Nat) : Nat :=
  bif b.a then
    bif Nat.ble e 16 && Nat.beq (Nat.mod e 2) 0 then ten b x m e else 0
  else
    bif Nat.ble e 17 && Nat.beq (Nat.mod e 2) 1 then Nat.lor (usual b x m e) (rival b x m e)
    else 0

def filterOut (b : Batch) (out : Finish) (e x y m : Nat) : Bool :=
  let m' := passes b x m e
  Nat.beq m' 0 || out e x y m'

end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon
