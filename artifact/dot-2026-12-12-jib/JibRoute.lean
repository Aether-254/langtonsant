import JibPeak
import JibBend

/-!
# The two displacement classes of a 24-step gap

The incoming q₂ value distinguishes the two possibilities
on original records; the conclusion does not assert separate
realizations of the two cases.
-/
namespace LangtonsAnt.Pigment.Jib
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

variable {a : Int}

theorem fork (z : Span f r t u o p) (l : u=t+24) :
    (profile f.toState t r o 2=2 ∧ Shelf (viewed f.toState t r o) (-3)) ∨
    (profile f.toState t r o 2=3 ∧ profile f.toState t r o 3=2 ∧
      Shelf (viewed f.toState t r o) (-1)) := by
  rcases Wake.cases_of_high z.first with x|x|x
  · obtain ⟨a,c⟩ := Wake.light z.first x
    have w : ¬Wake.Switch (viewed f.toState t r o) := by
      rcases Wake.gaps z x with ⟨_,k,_⟩|⟨k,_⟩ <;> first | exact k | omega
    have h := z.first.site.arrival (by have g := z.first.high;omega)
    exact .inl ⟨x,western a c w (Spar.anchor (j:=22) z l).1 (Yard.white h (by decide))⟩
  · exact .inr ⟨x,central z l x⟩
  have y := (Yard.exact_ten z x).1;omega

theorem Shelf.exit (w : Shelf (viewed f.toState t r o) a) (z : Span f r t u o p)
    (l : u=t+24) : p=place r o (a+1,1-a) := by
  have x : (a,-a)=addPoint (a+1,1-a) (-1,-1) := by
    apply Prod.ext <;> simp only [addPoint] <;> omega
  have h : place r p (-1,-1)=place r (place r o (a+1,1-a)) (-1,-1) :=
    (Spar.anchor (j:=22) z l).2.symm.trans ((step_back w.target).trans (chain _ _ x))
  simp only [place,addPoint,Prod.mk.injEq] at h
  apply Prod.ext <;> simp only [place,addPoint] <;> omega

theorem displacement (z : Span f r t u o p) (l : u=t+24) :
    (profile f.toState t r o 2=2 ∧ p=place r o (-2,4)) ∨
    (profile f.toState t r o 2=3 ∧ profile f.toState t r o 3=2 ∧ p=place r o (0,2)) := by
  rcases fork z l with ⟨x,w⟩|⟨x,h,w⟩
  · exact .inl ⟨x,w.exit z l⟩
  exact .inr ⟨x,h,w.exit z l⟩

#print axioms fork
#print axioms Shelf.exit
#print axioms displacement
end LangtonsAnt.Pigment.Jib
