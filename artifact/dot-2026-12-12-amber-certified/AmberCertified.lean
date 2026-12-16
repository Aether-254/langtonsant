import AmberChecked
import AmberSlope
import ShoalCertified

/-! # Sharp slope-six support and the width cap through period 152 -/
namespace LangtonsAnt.RankPorts.TwinWall.Amber
open Shoal Swell
variable {P : Nat} {r : Nat → Bool} {A B C : Int}

theorem narrow (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hp : P≤152) : layerWidth P r≤16 :=
  Pending.narrow Cyan.checked upper_checked h hd hp

theorem minimum (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hw : 18≤layerWidth P r) : 156≤P :=
  Pending.minimum Cyan.checked upper_checked h hd hw

theorem physical {s : State} {T : Nat} {v : Point}
    (hf : FiniteSupport s.board) (h : HighwayFrom s T P v)
    (hx : v.1.natAbs=2) (hy : v.2.natAbs=2) (hp : P≤152) :
    ∃ W, DiagonalFrame.Exact s T v W ∧ W%2=0 ∧ W≤16 :=
  Pending.physical Cyan.checked upper_checked hf h hx hy hp

theorem upper_price (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (hw : 11≤layerWidth P r) (hc : charge P r true 9≤37) :
    47≤charge P r true 11 :=
  floor upper_checked h hd hw hc

theorem no_contact (n : Nat) : ¬Hit n :=
  Pending.no_hit third_clear Sunset.checked Cyan.checked upper_checked n

theorem steps (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2)) :
    6*layerWidth P r+44≤(P:Int) :=
  Pending.steps third_clear Sunset.checked Cyan.checked upper_checked h hd

theorem optimal (ha : 0≤A) (hs : A≤6*B) : Bound A B C ↔ C≤104*B-10*A :=
  Pending.support third_clear Sunset.checked Cyan.checked upper_checked ha (by omega) hs

theorem physical_optimal (ha : 0≤A) (hs : A≤6*B) : Difference A B C ↔ C≤104*B-10*A :=
  Pending.physical_support third_clear Sunset.checked Cyan.checked upper_checked ha (by omega) hs

theorem equality_case (ha : 0≤A) (hb : 0<B) (hs : A≤6*B)
    (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    (he : A*layerWidth P r+(104*B-10*A)=B*(P:Int)) :
    (P=104 ∧ layerWidth P r=10) ∨ (A=6*B ∧ 6*layerWidth P r+44=(P:Int) ∧
      ((P=140 ∧ layerWidth P r=16) ∨ (164≤P ∧ 20≤layerWidth P r))) :=
  Pending.equality_case third_clear Sunset.checked Cyan.checked upper_checked ha hb hs h hd he

theorem congestion (h : ConsistentWord P r) (hd : wordDrift P r=(2,-2))
    {k : Nat} (he : layerWidth P r=20+2*(k:Int)) :
    6*layerWidth P r+44+2*(excess (load P r) k:Int) ≤ (P:Int) ∧
    2*crowded (load P r) k ≤ excess (load P r) k :=
  Pending.density deeper_checked upper_checked h hd he

theorem tight (w : Word) (hw : 20≤w.span) (hp : w.P=6*w.span+44)
    {d n : Nat} (hd : 9≤d) (hn : 11≤n) (he : d+n=w.span) (ho : d%2=1) :
    w.mass false d=3*d+9+inward w false d ∧
    w.mass true n=3*n+7+inward w true n ∧
    inward w false d+inward w true n=6 :=
  Pending.tight deeper_checked upper_checked w hw hp hd hn he ho

theorem endpoints (w : Word) (hw : 20≤w.span) (hp : w.P=6*w.span+44) :
    (w.mass false 9=40 ∨ w.mass false 9=41) ∧ (w.mass true 9=38 ∨ w.mass true 9=39) ∧
    42≤w.mass true 11 ∧ w.mass true 11≤45 :=
  Pending.endpoints deeper_checked upper_checked w hw hp

end LangtonsAnt.RankPorts.TwinWall.Amber
