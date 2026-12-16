import MastShelf
import RudderNext

/-!
# The successor of a gap of 22 has sparse upper support

Only A₁ and possibly A₋₁ can have been seen before the second
pivot. This proves the SILL vacancy test and a wait at least 28
after the next record, conditional on the 22-gap.
-/
namespace LangtonsAnt.Pigment.Mast
open Inlet Sluice Tack
open Buoy (place)
set_option maxHeartbeats 740000
variable {f : FiniteState} {r : Direction} {o p q : Point}
  {t u i : Nat} {x : Int}

theorem difference {a b c d : Point} (h : place r o a=place r p b)
    (g : place r o c=place r p d) : a.1-c.1=b.1-d.1 := by
  cases r <;> simp only [place,addPoint,rotatePoint,Prod.mk.injEq] at h g <;> omega

theorem marked (z : Span f r t u o p) (l : u=t+22)
    (b : i+2<u) (h : (run f.toState i).pos=place r p (A x)) :
    x=1 ∨ x= -1 := by
  have y : Bight.level r (run f.toState i).pos=Bight.level r o := by
    rw [h,Bight.shifted,z.rise,Sluice.layer x];omega
  have n : t≤i := Nat.le_of_not_gt fun j => (Int.ne_of_lt (z.first.site.past i j)) y
  have m := shelf z l (i-t) (by omega) (by
    rw [viewed,←run_add,show t+(i-t)=i by omega]
    rw [Inlet.offset r o f.toState i] at y;omega)
  let s := viewed f.toState t r o
  have a : place r o (run s (i-t)).pos=place r p (A x) := by
    have e := step_back (s:=f.toState) (t:=t) (r:=r) (o:=o) (j:=i-t) rfl
    rw [show t+(i-t)=i by omega,h] at e
    exact e.symm
  have v : place r o (run s 20).pos=place r p (-1,-1) := by
    have e := step_back (s:=f.toState) (t:=t) (r:=r) (o:=o) (j:=20) rfl
    exact e.symm.trans (anchor z l).2
  have w := difference a v
  simp only [A,s] at w
  omega

theorem footprint (z : Span f r t u o p) (l : u=t+22) :
    Ready f.toState u r p ∧
    (∀ x, 3≤x → profile f.toState u r p x=0) ∧
    Sill.Vacant f.toState u r p := by
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  rw [Ready,normalized,←space_iff]
  have c (x : Int) (w : x≠1) (u : x≠ -1) :
      upperHits (normalize r p f.toState) n x=0 := by
    apply Nat.eq_zero_of_not_pos
    intro v
    obtain ⟨i,b,h⟩ := positive.mp v
    have y := marked (x:=x) z l (i:=i) (by omega) ((here ..).mpr h)
    omega
  refine ⟨e.three.mpr (c 2 (by decide) (by decide)),?_,c 0 (by decide) (by decide),
    c 3 (by decide) (by decide),fun j m => c j (by omega) (by omega)⟩
  intro x h
  exact (e.hole (by omega : x≠2)).mpr
    ⟨c x (by omega) (by omega),c (x-1) (by omega) (by omega)⟩

#print axioms difference
#print axioms marked
#print axioms footprint
end LangtonsAnt.Pigment.Mast
