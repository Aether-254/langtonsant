import InletReceipt

/-!
# Four compulsory steps and ten conditional ones

The board may be arbitrary away from the displayed pre-read colors.
All coordinates refer to the previous record chart. The longer sweep
is conditional on the absence of the old (−2,0) mark and presence of
the (−2,−1) mark. Its two probes of (−2,1) are at indices 5 and 13.
-/
namespace LangtonsAnt.Pigment.Tack
open Inlet
set_option maxHeartbeats 830000
variable {s : State} {j : Nat} {p q : Point} {d : Direction} {b : Bool}

structure Pin (s : State) (j : Nat) (p : Point) (d : Direction) : Prop where
  atP : (run s j).pos=p
  face : (run s j).dir=d

theorem Pin.next (a : Pin s j p d) (h : (run s j).board p=b) :
    Pin s (j+1) (move p (turn b d)) (turn b d) := by
  have y := turn_into s j
  rw [readColor,a.atP,h,a.face] at y
  exact ⟨by rw [←move_into,a.atP,←y],y.symm⟩

theorem Pin.keep (a : Pin s j p d) (h : (run s j).board q=b)
    (x : q≠p) : (run s (j+1)).board q=b := (other (by rw [a.atP];exact x)).trans h

theorem Pin.toggle (a : Pin s j p d) (h : (run s j).board p=b) :
    (run s (j+1)).board p=(!b) := by
  rw [self_read a.atP,readColor,a.atP,h]

structure Four (s : State) : Prop where
  zero : Pin s 0 (0,0) .east
  c0 : s.board (0,0)=false
  c1 : s.board (0,-1)=false
  c2 : s.board (-1,-1)=false
  c3 : s.board (-1,0)=true

structure Sweep (s : State) : Prop extends Four s where
  c4 : s.board (-2,0)=false
  c5 : s.board (-2,1)=false
  c6 : s.board (-1,1)=false
  c9 : s.board (-2,-1)=true

theorem Four.turns (a : Four s) :
    Pin s 1 (0,-1) .south ∧ Pin s 2 (-1,-1) .west ∧
    Pin s 3 (-1,0) .north ∧ Pin s 4 (-2,0) .west := by
  have z := a.zero
  have x : Pin s 1 (0,-1) .south := z.next a.c0
  have y : Pin s 2 (-1,-1) .west := x.next (z.keep a.c1 (by decide))
  have v : Pin s 3 (-1,0) .north :=
    y.next (x.keep (z.keep a.c2 (by decide)) (by decide))
  have w : Pin s 4 (-2,0) .west :=
    v.next (y.keep (x.keep (z.keep a.c3 (by decide)) (by decide)) (by decide))
  exact ⟨x,y,v,w⟩

#print axioms Pin.next
#print axioms Pin.keep
#print axioms Pin.toggle
#print axioms Four.turns
end LangtonsAnt.Pigment.Tack
