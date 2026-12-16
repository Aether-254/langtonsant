import MastRush

/-!
# Western and side retreats reaching the next pivot in time

Only the origin is on the starting diagonal before the pivot.
The lower neighbor of that origin is white at time eight and
cannot be updated before time nineteen.
-/
namespace LangtonsAnt.Pigment.Mast
open Inlet Tack
open Wake (tax)
set_option maxHeartbeats 790000
variable {s : State} {a : Int} {k i : Nat} {q : Point}

def Shelf (s : State) := ∀ i<20, weight (run s i).pos=0 →
    (run s i).pos.1=(run s 20).pos.1 ∨ (run s i).pos.1=(run s 20).pos.1+2

theorem carry (m : Nat) (l : m≤19) (w : (run s m).board (a-1,-a)=false)
    (x : ∀ i, m≤i → i≤17 → (run s i).pos.1<a-1) (z : s.pos=(0,0)) :
    (run s 19).board (a-1,-a)=false := by
  rw [show 19=m+(19-m) by omega,run_add,board_unchanged_of_avoids]
  · exact w
  intro i b h
  rw [←run_add] at h
  by_cases y : m+i=18
  · rw [y] at h
    have j := Wake.chess s 18
    rw [h,z] at j
    unfold weight at j
    omega
  have j := x (m+i) (by omega) (by omega)
  rw [h] at j
  exact Int.lt_irrefl _ j

theorem shallow (a : Wake.Lamps s) (z : Anchor s)
    (x : Line s 0 k) (b : k≤12) (d : Wake.Below s 14) : Shelf s := by
  obtain ⟨j,l,v⟩ := z.hit
  have e : j=0 := by
    by_cases n : j=0
    · exact n
    have w := d j (by omega) (by omega)
    rw [v,z.level] at w;omega
  have p : (run s 20).pos.1=0 := by rw [←v,e,a.zero.atP]
  have c : (run s 8).board (-1,0)=false := a.corners.2.2.2.2.2.1
  have w : (run s 19).board ((0:Int)-1,-(0:Int))=false := by
    apply carry (s:=s) 8 (by decide) c _ a.zero.atP
    intro i m n
    by_cases y : k≤i
    · exact x.before y n
    have h := Wake.travel (run s 8) (i-8)
    rw [←run_add,show 8+(i-8)=i by omega,a.retreat.1.atP,a.retreat.1.face,
      show tax .west=1 by rfl] at h
    have u : tax (run s i).dir≤1 := by unfold tax;split <;> omega
    simp only at h;omega
  intro i l h
  by_cases y : i<k
  · by_cases m : i=0
    · rw [m,a.zero.atP,p];exact .inl rfl
    have k := d i (by omega) (by omega)
    omega
  have j := x.clear z p w (by omega) l
  omega

#print axioms carry
#print axioms shallow
end LangtonsAnt.Pigment.Mast
