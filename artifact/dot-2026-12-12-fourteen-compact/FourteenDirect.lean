import FourteenQuick

/-!
# Direct natural-number operations for row evaluation

Only the evaluator's spelling of natural-number primitives changes.
All equalities with the earlier checker are definitional.
-/
namespace LangtonsAnt.Fourteen.Table
open Corner
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def directSub (S : Sets) (s t : Nat) : Bool :=
  Nat.beq s t || Nat.beq (Nat.land (S s) (S t)) (S s)

def directSlot (p f : Nat) : Nat :=
  Nat.land (Nat.shiftRight p (Nat.mul 16 f)) 65535

def directEntrance (f : Nat) : Nat :=
  Nat.mul 2 (Nat.div (Nat.add f 1) 2)

def directFits (r : Pattern) (b f q : Nat) : Bool :=
  (Nat.beq r.e (directEntrance f) && Nat.ble r.price q &&
      Nat.beq (Nat.land b r.care) r.want) &&
    if Nat.beq r.kind 15 then Nat.blt r.finalP r.price &&
      seed (Nat.xor b r.flips) r.finalP r.finalH else true

def Graph.directAck (G : Graph) (b q L R f tag : Nat) : Bool :=
  bif Nat.blt tag 33554432 then
    let t := G.header tag
    Nat.blt tag G.n && Nat.beq (Nat.shiftRight t 42) b && Nat.beq (Nat.land t 15) f &&
      Nat.ble (Nat.land (Nat.shiftRight t 36) 63) q &&
      directSub G.low.sets (directSlot (G.low.panel L) f) (Nat.land (Nat.shiftRight t 4) 65535) &&
      directSub G.high.sets (directSlot (G.high.panel R) f) (Nat.land (Nat.shiftRight t 20) 65535)
  else
    let i := Nat.sub tag 33554432
    let p := G.pattern i
    Nat.blt i G.count && (Nat.beq p.kind 0 || Nat.beq p.kind 15) && directFits p b f q

def Book.directChoose (A : Book) (high : Bool) (s d b h i : Nat) : Bool :=
  let w := A.move i
  Nat.blt s A.nr && Nat.blt i A.nm && Nat.beq (Nat.land w 65535) (A.id s d) &&
    Nat.beq (Nat.land (Nat.shiftRight w 16) 4095) (bif Nat.beq d 0 then 0 else fastClip high d b) &&
    Nat.beq (Nat.land (Nat.shiftRight w 28) 15) h &&
    Nat.beq (Nat.land (Nat.shiftRight w 32) 7) d

def Graph.directEdge (G : Graph) (a l r q z h d i j refs : Nat) : Bool :=
  Nat.blt d q && G.low.directChoose false l d z h i && G.high.directChoose true r d z h j &&
    let L := Nat.shiftRight (G.low.move i) 35
    let R := Nat.shiftRight (G.high.move j) 35
    eachRef (G.directAck (Nat.shiftRight z (Nat.mul 15 d)) (Nat.sub q d) L R) 14
      (Nat.land (Nat.land (G.lowMask L) (G.highMask R)) (allowed a h d)) refs

def Graph.direct (G : Graph) (k : Nat) : Bool :=
  let t := G.header k
  let x := G.detail k
  let i := Nat.land x 1048575
  let p := G.pattern i
  let b := Nat.shiftRight t 42
  let a := Nat.land t 15
  let q := Nat.land (Nat.shiftRight t 36) 63
  Nat.blt i G.count && Nat.ble 1 p.kind && Nat.ble p.kind 13 &&
    directFits p b a q &&
    G.directEdge a (Nat.land (Nat.shiftRight t 4) 65535) (Nat.land (Nat.shiftRight t 20) 65535)
      q (Nat.xor b p.flips) p.kind (Nat.land (Nat.shiftRight x 52) 7)
      (Nat.land (Nat.shiftRight x 20) 65535) (Nat.land (Nat.shiftRight x 36) 65535)
      (Nat.shiftRight x 55)

theorem directSub_eq : directSub=contained := rfl
theorem directSlot_eq : directSlot=slot := rfl
theorem directEntrance_eq : directEntrance=entrance := rfl
theorem directFits_eq (p : Pattern) (b a q : Nat) :
    directFits p b a q=p.quickFits b (entrance a) q := rfl
theorem Graph.directAck_eq : Graph.directAck=Graph.quickAck := rfl
theorem Book.directChoose_eq : Book.directChoose=Book.quickChoose := rfl
theorem Graph.directEdge_eq : Graph.directEdge=Graph.quickEdge := rfl
theorem Graph.direct_eq : Graph.direct=Graph.quickCheck := rfl

#print axioms Graph.direct_eq
end LangtonsAnt.Fourteen.Table
