import SparZone

/-!
# Propagating the remote certificate to any later time

From step 28 onward each perch has either a horizontal or
a vertical travel deficit. For an east pivot at step 32 only
the horizontal inequality is compatible with its heading.
-/
namespace LangtonsAnt.Pigment.Spar
open Inlet Sluice Tack
open Buoy (place)
open Wake (tax)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r d : Direction} {o p q : Point}
  {i j k n t u v : Nat}

def Far (s : State) := ∀ i, 28≤i → Tern.Far i (run s i).pos (run s i).dir

theorem remote (a : Tern.Retreat s) : Far s := by
  obtain ⟨k,p,d,b,_,x,h⟩ := a.remote
  intro i l
  have u := Wake.travel (run s k) (i-k)
  have v := Tern.climb (run s k) (i-k)
  rw [←run_add,show k+(i-k)=i by omega,x.atP,x.face] at u v
  unfold Tern.Far at h ⊢
  exact ⟨by have e := h.1;omega,by have e := h.2.1;omega,by have e := h.2.2;omega⟩

theorem Far.mid (a : Far s) (l : 28≤i) (m : i<30) :
    (run s i).pos≠(-2,1) := by
  intro h
  have v := (a i l).2.1
  rw [h] at v
  have b : 0≤tax (run s i).dir ∧ tax (run s i).dir≤1 := by unfold tax;split <;> omega
  simp only at v
  omega

theorem rush {x y : Int} (h : Pin s 32 (x,y) .east) (l : i≤32)
    (m : 2*(run s i).pos.1-tax (run s i).dir+33-2*x≤i ∨
      2*(run s i).pos.2+tax (run s i).dir+32-2*y≤i) :
    2*(run s i).pos.1+32-2*x≤i := by
  have v := Tern.climb (run s i) (32-i)
  rw [←run_add,show i+(32-i)=32 by omega,h.atP,h.face,show tax .east=1 by rfl] at v
  have b : tax (run s i).dir≤1 := by unfold tax;split <;> omega
  simp only at v
  omega

theorem Far.right (a : Far s) (h : Pin s 32 (0,0) .east) (l : 28≤i) (b : i≤32) :
    2*(run s i).pos.1+32≤i := by
  have m := rush h b (by have z := (a i l).1;omega)
  omega

theorem Far.left (a : Far s) (h : Pin s 32 (-2,2) .east) (l : 28≤i) (b : i≤32) :
    2*(run s i).pos.1+36≤i := by
  have m := rush h b (by have z := (a i l).2.2;omega)
  omega

#print axioms remote
#print axioms Far.mid
#print axioms rush
#print axioms Far.right
#print axioms Far.left
end LangtonsAnt.Pigment.Spar
