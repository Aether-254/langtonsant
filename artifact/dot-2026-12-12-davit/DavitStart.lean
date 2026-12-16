import DavitSweep

/-!
# The incoming count at a gap of exactly 26

The source must have q₂=2 and cannot use the two-black
switch. This claim is distinct from the target's new count.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem long (a : Sweep s) (x : s.board (-3,1)=true) (w : s.board (-3,0)=false)
    (z : Spar.Anchor s 24) : False := by
  have y : Pin s 24 (0,0) .east := by
    obtain ⟨i,b,h⟩ := z.hit
    have q := Mast.equal h
    have m : weight (run s i).pos=0 := by rw [h,z.level]
    by_cases g : i=0
    · rw [g,a.zero.atP] at h;exact ⟨h.symm,z.face⟩
    by_cases j : i<6
    · have d := Rudder.six a.toFour i (by omega) j;omega
    have d := Rudder.twelve a x (i-6) (by omega) (by omega)
    rw [←run_add,show 6+(i-6)=i by omega] at d;omega
  obtain ⟨h,b⟩ := Yard.corner a
  have q : (run s 14).board (-3,1)=true := by rw [b];exact x
  have u : (run s 14).board (-3,0)=false := by rw [b];exact w
  have p : Pin s 15 (-3,0) .south := h.next q
  have r : Pin s 16 (-4,0) .west := p.next (h.keep u (by decide))
  apply whites r _ _ y
  · rw [Yard.paint p.atP,Yard.paint h.atP,b]
    change (!(!(!s.board (-1,0))))=false
    rw [a.c3];rfl
  rw [Yard.paint p.atP,Yard.paint h.atP,b]
  change (!(!s.board (-1,-1)))=false
  rw [a.c2];rfl

theorem incoming (z : Span f r t u o p) (l : u=t+26) :
    profile f.toState t r o 2=2 ∧ ¬Wake.Switch (viewed f.toState t r o) := by
  rcases Wake.cases_of_high z.first with x|x|x
  · rcases Wake.gaps z x with ⟨_,b,_⟩|⟨g,_⟩
    · omega
    exact ⟨x,g⟩
  · have d : profile f.toState t r o 3=2 := by
      rcases Rudder.gaps z x with ⟨_,b⟩|⟨_,b⟩|⟨b,_⟩ <;> omega
    obtain ⟨n,rfl,e⟩ := fresh z.first.site z.first.high
    rw [normalized] at x d
    rcases Yard.receipt e x with ⟨b,_⟩|⟨b,_⟩|⟨_,c,w⟩
    · omega
    · omega
    exact False.elim (long (Tack.long e x) c w (Spar.anchor (j:=24) z l).1)
  have b := (Yard.exact_ten z x).1;omega

#print axioms long
#print axioms incoming
end LangtonsAnt.Pigment.Davit
