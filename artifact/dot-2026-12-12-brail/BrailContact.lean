import BrailRange

/-!
# Converting a predecessor-layer visit to the source chart

No point at the starting record's level can have been
visited before that record. The two coordinate systems stay
in the same chart, so the shift uses no change of orientation.
-/
namespace LangtonsAnt.Pigment.Brail
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
open Davit
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem localHit (m : p=place r o (x+1,1-x))
    (h : (run (viewed s t r o) j).pos=(x+1-y,y-x-1)) :
    (run (normalize r p s) (t+j)).pos=A y := by
  have a : (x+1-y,y-x-1)=addPoint (x+1,1-x) (A y) := by
    apply Prod.ext <;> simp only [addPoint,A] <;> omega
  rw [←here,m]
  exact (step_back h).trans (chain _ _ a)

theorem beginning (z : Span f r t u o p)
    (h : (run (normalize r p f.toState) i).pos=A y) : t≤i := by
  have e := (Inlet.here ..).mpr h
  have c : Bight.level r (run f.toState i).pos=Bight.level r o := by
    rw [e,Bight.shifted,z.rise,Sluice.layer y];omega
  exact Nat.le_of_not_gt fun d => (Int.ne_of_lt (z.first.site.past i d)) c

theorem strong (z : Span f r t (n+3) o p) (l : n+3=t+26) (b : i<n+1)
    (h : (run (normalize r p f.toState) i).pos=A y) : y≠2 := by
  intro e;subst y
  obtain ⟨j,g,w⟩ := fresh z.last z.high.high
  have a : j=n := by omega
  subst j
  have v := outgoing z l
  rw [Ready,normalized] at v
  exact Nat.ne_of_gt (positive.mpr ⟨i,b,h⟩) (w.three.mp v)

theorem cut (z : Span f r t (n+3) o p) (l : n+3=t+26)
    (a : Bow (viewed f.toState t r o) x)
    (g : (run (viewed f.toState t r o) 16).pos=(x,-x))
    (h : (run (viewed f.toState t r o) 18).pos=(x+1,-x-1)) : False := by
  obtain ⟨j,c,e⟩ := fresh z.last z.high.high
  have m := Davit.exit z l a.toDock
  refine e.early (i:=1) (k:=t+16) (by omega) (localHit (j:=16) (t:=t) m ?_) (localHit (j:=18) (t:=t) m ?_)
  · rw [g];apply Prod.ext <;> simp only <;> omega
  rw [h];apply Prod.ext <;> simp only <;> omega

#print axioms localHit
#print axioms beginning
#print axioms strong
#print axioms cut
end LangtonsAnt.Pigment.Brail
