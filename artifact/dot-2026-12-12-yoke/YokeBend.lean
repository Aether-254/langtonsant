import JibNext

/-!
# A forced descent at 21 or 23

The three-count receipt supplies two white squares in
addition to SPAR's basic chart. No assumption on the old-loop
colors at (−3,−1) and (−3,−2) is needed.
-/
namespace LangtonsAnt.Pigment.Yoke
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

def Drops (s : State) :=
  Pin s 21 (-4,-1) .south ∨ Pin s 23 (-3,0) .south

theorem descend (a : Spar.Chart s)
    (x : (run s 20).board (-4,1)=false) (l : (run s 20).board (-3,1)=false) :
    Drops s := by
  have p := a.start
  cases b : (run s 20).board (-4,0) with
  | true => exact .inl (p.next b)
  | false =>
    have j : Pin s 21 (-4,1) .north := p.next b
    have m : Pin s 22 (-3,1) .east := j.next (p.keep x (by decide))
    exact .inr (m.next (j.keep (p.keep l (by decide)) (by decide)))

theorem drops (v : High f u r p) (b : Jib.Bare f.toState u r p) :
    Drops (viewed f.toState u r p) := by
  have a := Jib.chart v b
  obtain ⟨n,rfl,e⟩ := fresh v.site v.high
  obtain ⟨h,m,j⟩ := b
  rw [Ready,normalized] at h
  rw [normalized] at m j
  have x : (run (normalize r p f.toState) (n+3)).board (-3,1)=false := by
    rcases Yard.receipt e h with ⟨_,x⟩|⟨k,_⟩|⟨k,_⟩
    · exact x
    · omega
    omega
  have y := (Tern.shadow (Tack.long e h) x (Rudder.clean e m)
    (Lumen.first_lane e.toArrival (by decide) (by decide))
    (Yard.white e.toArrival (by decide))).2.2
  apply descend a
  · rw [viewed,y];exact Tern.empty_four e j
  rw [viewed,y]
  change (!(!(run (normalize r p f.toState) (n+3)).board (-3,1)))=false
  rw [x];rfl

#print axioms descend
#print axioms drops
end LangtonsAnt.Pigment.Yoke
