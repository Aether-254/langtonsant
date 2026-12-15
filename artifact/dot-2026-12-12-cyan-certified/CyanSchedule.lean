import CyanTrial

/-!
# An upper quota ramp with a gate after eleven cuts

A 148-tick horizon is used for the projection, not as an assumption
on the underlying physical period. The lower six-cut test leaves its
seventh stage empty: the post-six gate alone is checked.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Cyan
open Packed

def horizon : WideHorizon := ⟨148,by decide,by decide⟩

def liftCap (a : Nat) (c : Cursor) : Nat × Nat :=
  if c.depth<9 then (9,a)
  else if c.depth=9 then (10,a+9)
  else if c.depth=10 then (11,a+17)
  else (12,if 31≤c.even then 59 else a+25)

def gate (c : Cursor) : Bool :=
  c.depth != 11 || (49≤c.even+c.oddCost &&
    (c.even+c.oddCost != 49 || c.even≤29))

def upper (a : Nat) : Trial := ⟨⟨true,12,liftCap a⟩,horizon,gate⟩

def six : Trial := ⟨⟨false,7,fun c => if c.depth<6 then (6,16) else (7,0)⟩,horizon,
  fun c => c.depth != 6 || (15 ≤ c.even+c.oddCost && c.even == 6)⟩

def seven : Probe := ⟨false,7,22⟩

end LangtonsAnt.RankPorts.TwinWall.Cyan
