import DavitLimit
import DavitElbow

/-!
# The exact incoming and outgoing counts of a 26-step span

These are necessary conditions on an actual pair of high
east records. No board realizing the configuration is assumed
or produced by the argument.
-/
namespace LangtonsAnt.Pigment.Davit
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat} {x y : Int}

theorem notTwo (z : Span f r t u o p) (l : u=t+26) :
    profile f.toState u r p 2≠2 := by
  obtain ⟨x,w⟩ := dock z l
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  have g : n=t+19+4 := by omega
  subst n
  rw [normalized]
  intro k
  have b := back (t:=t) (exit z l w) e k
  rcases credit w with h|⟨d,a⟩|v
  · exact origin z l w e k h
  · subst x
    obtain ⟨j,rfl,d⟩ := fresh z.first.site z.first.high
    exact elbow a w.toLaunch
      (Lumen.first_lane d.toArrival (by decide) (by decide)) b
  exact cost b.way v

theorem outgoing (z : Span f r t u o p) (l : u=t+26) :
    Ready f.toState u r p := by
  have a := cap z l
  have b := notTwo z l
  unfold Ready
  rcases Wake.cases_of_high z.high with x|x|x <;> omega

theorem transition (z : Span f r t u o p) (l : u=t+26) :
    profile f.toState t r o 2=2 ∧ ¬Wake.Switch (viewed f.toState t r o) ∧
    profile f.toState u r p 2=3 :=
  ⟨(incoming z l).1,(incoming z l).2,outgoing z l⟩

theorem isolated (z : Span f r t u o p) (l : u=t+26) (w : Span f r u v p q) :
    v≠u+26 := by
  intro h
  have b := (transition z l).2.2
  have a := (incoming w h).1
  omega

#print axioms notTwo
#print axioms outgoing
#print axioms transition
#print axioms isolated
end LangtonsAnt.Pigment.Davit
