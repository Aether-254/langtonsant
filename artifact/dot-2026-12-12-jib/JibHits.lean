import JibRoute

/-!
# The two touched sites before the closing pivot

Coordinates Aᵢ are relative to the newly reached record.
A₁ is the closing pivot; Aₐ₊₁ is the first record's origin.
No other Aᵢ is queried before the closing pivot.
-/
namespace LangtonsAnt.Pigment.Jib
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

variable {a x : Int}

theorem Shelf.only (g : Shelf (viewed f.toState t r o) a)
    (z : Span f r t u o p) (l : u=t+24)
    (b : i+2<u) (h : (run f.toState i).pos=place r p (A x)) :
    x=1 ∨ x=a+1 := by
  have y : Bight.level r (run f.toState i).pos=Bight.level r o := by
    rw [h,Bight.shifted,z.rise,Sluice.layer x];omega
  have n : t≤i := Nat.le_of_not_gt fun j => (Int.ne_of_lt (z.first.site.past i j)) y
  have m := g.early (i-t) (by omega) (by
    rw [viewed,←run_add,show t+(i-t)=i by omega]
    rw [Inlet.offset r o f.toState i] at y;omega)
  let s := viewed f.toState t r o
  have c : place r o (run s (i-t)).pos=place r p (A x) := by
    have e := step_back (s:=f.toState) (t:=t) (r:=r) (o:=o) (j:=i-t) rfl
    rw [show t+(i-t)=i by omega,h] at e
    exact e.symm
  have v : place r o (a,-a)=place r p (-1,-1) :=
    (step_back g.target).symm.trans (Spar.anchor (j:=22) z l).2
  have w := Mast.difference c v
  simp only [A,s] at w
  omega

theorem Shelf.hits (g : Shelf (viewed f.toState t r o) a)
    (z : Span f r t (n+3) o p) (l : n+3=t+24) (e : Fresh (normalize r p f.toState) n) :
    0<upperHits (normalize r p f.toState) n x ↔ x=1 ∨ x=a+1 := by
  constructor
  · intro b
    obtain ⟨i,h,y⟩ := positive.mp b
    exact g.only z l (i:=i) (by omega) ((here ..).mpr y)
  rintro (rfl|rfl)
  · rw [upperHits,e.fixed];decide
  refine positive.mpr ⟨t,by omega,(here ..).mp ?_⟩
  rw [z.first.site.endAt,g.exit z l]
  have h : (0,0)=addPoint (a+1,1-a) (A (a+1)) := by
    apply Prod.ext <;> simp only [addPoint,A] <;> omega
  exact (Inlet.zero r o).symm.trans (chain r o h)

#print axioms Shelf.only
#print axioms Shelf.hits
end LangtonsAnt.Pigment.Jib
