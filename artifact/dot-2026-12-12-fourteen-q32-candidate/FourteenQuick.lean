import FourteenTableShard

/-! A short-circuit version of the row check. The two algorithms agree
on all inputs (not just on well-formed tables). -/
namespace LangtonsAnt.Fourteen.Table
open Corner
set_option maxHeartbeats 0

def contained (S : Sets) (s t : Nat) : Bool :=
  (s==t) || sub (S s) (S t)

theorem contained_eq (S : Sets) (s t : Nat) :
    contained S s t = sub (S s) (S t) := by
  by_cases he : s=t
  · simp [he,contained,sub]
  simp [he,contained]

def Pattern.quickFits (r : Pattern) (b e q : Nat) : Bool :=
  (r.e==e && Nat.ble r.price q && ((b &&& r.care)==r.want)) &&
    if r.kind==15 then Nat.blt r.finalP r.price && seed (b ^^^ r.flips) r.finalP r.finalH
    else true

theorem Pattern.quickFits_eq (r : Pattern) (b e q : Nat) :
    r.quickFits b e q = r.fits b e q := by
  have h : Nat.blt r.finalP r.price=decide (r.finalP<r.price) := by
    apply Bool.eq_iff_iff.mpr; simp
  apply Bool.eq_iff_iff.mpr
  simp [quickFits,fits,h,and_assoc]

def Graph.quickAck (G : Graph) (b q L R f tag : Nat) : Bool :=
  bif Nat.blt tag 33554432 then
    let t := G.header tag
    Nat.blt tag G.n && visible t == b && label t == f && Nat.ble (price t) q &&
    contained G.low.sets (slot (G.low.panel L) f) (lowId t) &&
    contained G.high.sets (slot (G.high.panel R) f) (highId t)
  else
    let i := tag-33554432
    let t := G.pattern i
    Nat.blt i G.count && (t.kind==0 || t.kind==15) && t.quickFits b (entrance f) q

theorem Graph.quickAck_eq (G : Graph) (b q L R : Nat) :
    G.quickAck b q L R = G.ack b q L R := by
  funext f tag
  have he : Nat.blt tag 33554432=decide (tag<33554432) := by
    apply Bool.eq_iff_iff.mpr;simp
  apply Bool.eq_iff_iff.mpr
  by_cases h : tag < 33554432 <;>
    simp [quickAck,ack,he,h,contained_eq,bits,Pattern.quickFits_eq]

def Book.quickChoose (A : Book) (high : Bool) (s d b h i : Nat) : Bool :=
  let w := A.move i
  Nat.blt s A.nr && Nat.blt i A.nm && source w == A.id s d &&
    clip w == (bif d==0 then 0 else fastClip high d b) &&
    port w == h && shift w == d

theorem Book.quickChoose_eq (A : Book) (high : Bool) (s d b h i : Nat) :
    A.quickChoose high s d b h i = A.choose high s d b h i := by
  apply Bool.eq_iff_iff.mpr
  by_cases he : d=0
  · simp [quickChoose,choose,he,fastClip,twoBitLane]
  simp [quickChoose,choose,he]

def Graph.quickEdge (G : Graph) (a l r q z h d i j refs : Nat) : Bool :=
  Nat.blt d q && G.low.quickChoose false l d z h i && G.high.quickChoose true r d z h j &&
    let L := destination (G.low.move i)
    let R := destination (G.high.move j)
    eachRef (G.quickAck (z >>> (15*d)) (q-d) L R) 14
      (G.lowMask L &&& G.highMask R &&& allowed a h d) refs

theorem Graph.quickEdge_eq (G : Graph) (a l r q z h d i j refs : Nat) :
    G.quickEdge a l r q z h d i j refs = G.edge a l r q z h d i j refs := by
  apply Bool.eq_iff_iff.mpr
  simp [quickEdge,edge,responses,quickAck_eq,Book.quickChoose_eq]

def Graph.quickCheck (G : Graph) (k : Nat) : Bool :=
  let t := G.header k
  let x := G.detail k
  let i := patternId x
  let pat := G.pattern i
  Nat.blt i G.count && Nat.ble 1 pat.kind && Nat.ble pat.kind 13 &&
    pat.quickFits (visible t) (entrance (label t)) (price t) &&
    G.quickEdge (label t) (lowId t) (highId t) (price t) (visible t ^^^ pat.flips)
      pat.kind (dropCount x) (lowMove x) (highMove x) (stream x)

theorem Graph.quickCheck_eq (G : Graph) :
    G.quickCheck=G.check := by
  funext k
  apply Bool.eq_iff_iff.mpr
  simp [quickCheck,check,Pattern.quickFits_eq,quickEdge_eq]

theorem Covered.of_quick {G : Graph} {i j : Nat} {D : Nat → Nat}
    (h : Range (G.withStream D).quickCheck i j) :
    Covered G i j := by
  rw [Graph.quickCheck_eq] at h
  exact Covered.of_range h

#print axioms Graph.quickCheck_eq
#print axioms Covered.of_quick

end LangtonsAnt.Fourteen.Table
