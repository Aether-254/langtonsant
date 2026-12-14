import FourteenReplay
import FourteenCorner

namespace LangtonsAnt.Fourteen

/-- A path west of the cut up to, but excluding, its first east arrival. -/
structure Segment (X B : Int) (s : State) (n : Nat) : Prop where
  band : ∀ i≤n, B≤weight (run s i).pos ∧ weight (run s i).pos≤B+14
  west : ∀ i<n, lambda (run s i).pos < 2*X-B
  arrive : lambda (run s n).pos=2*X-B
  east : (run s n).dir=.east

/-- Even labels are regular launches.  An odd label marks an immediate
    bounce from the northern return at the preceding porch. -/
def shot (B : Int) (s : State) : Nat :=
  (weight s.pos-B).toNat - (if s.board (move s.pos .west) then 1 else 0)

def entrance (a : Nat) : Nat := 2*((a+1)/2)

/-- Left/right observer transfer is further restricted by the colour
    of the porch just used. -/
def permit (a h d f : Nat) : Bool :=
  if d>0 then f%2==0
  else if a==h+1 then f==h
  else f%2==0 || (a != h && f==h)

end LangtonsAnt.Fourteen
