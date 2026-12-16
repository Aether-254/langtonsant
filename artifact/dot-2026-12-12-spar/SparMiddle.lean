import SparBack

/-!
# The central perch forces a white approach

The old sweep touched (−2,2) at index 16. Relative to a record
with pivot (−1,1), that same site is A₂. A second contact four
steps before the new record would contradict the two/five split.
-/
namespace LangtonsAnt.Pigment.Spar
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

theorem middle (z : Span f r t u o p) (l : u=t+(i+2)+2) (h : 16<i)
    (m : (run (viewed f.toState t r o) 16).pos=(-2,2))
    (x : (run (viewed f.toState t r o) (i+2)).pos=(-1,1)) :
    (run (viewed f.toState t r o) (i+1)).board (-2,1)=false := by
  obtain ⟨a,v⟩ := anchor z l
  have b : place r (place r o (0,2)) (-1,-1)=place r p (-1,-1) :=
    (chain r o (p:=(-1,1)) (v:=(0,2)) (q:=(-1,-1)) rfl).symm.trans
      ((step_back x).symm.trans v)
  have c : place r o (0,2)=p := by
    simp only [place,addPoint,Prod.mk.injEq] at b
    apply Prod.ext <;> simp only [place,addPoint] <;> omega
  have bridge : place r o (-2,2)=place r p (A 2) := by rw [←c];exact chain _ _ rfl
  apply Bool.eq_false_iff.mpr
  intro y
  have w : (run (viewed f.toState t r o) i).pos=(-2,2) :=
    (upper (s:=viewed f.toState t r o) (i:=i) (x:=-1) (y:=1) ⟨x,a.face⟩ y).1
  obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
  have d := e.two.mpr ⟨t+i,by omega,(Inlet.here ..).mp ((step_back w).trans bridge)⟩
  have g := e.five.mpr ⟨t+16,by omega,(Inlet.here ..).mp ((step_back m).trans bridge)⟩
  omega

theorem carry (h : k≤j) (w : (run s j).pos=p)
    (safe : ∀ i, k≤i → i+4≤j → (run s i).pos≠p) :
    (run s j).board p=(run s k).board p := by
  rw [show j=k+(j-k) by omega,run_add,board_unchanged_of_avoids]
  intro i l g
  rw [←run_add] at g
  have a := Mast.equal (g.trans w.symm)
  exact safe (k+i) (by omega) (by omega) g

theorem Anchor.center (a : Anchor s j) (m : Tern.Trace s k) (v : j<k+8)
    (d : j%4=2) : Pin s j (-1,1) .east := by
  refine ⟨?_,a.face⟩
  have x := a.residue
  rcases a.perch m v with h|h|h
  · rw [h] at x;simp only at x;omega
  · exact h
  rw [h] at x;simp only at x;omega

#print axioms middle
#print axioms carry
#print axioms Anchor.center
end LangtonsAnt.Pigment.Spar
