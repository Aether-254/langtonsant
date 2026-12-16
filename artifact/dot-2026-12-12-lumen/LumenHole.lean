import InletReceipt

/-!
# Which rear bits are forced?

At a fresh record all of level −1 except the last entry is white.
If the two adjacent sites (−4,2) and (−3,1) on level −2 are
white and the source starts strictly below level −3 with (−4,1)
white, the gap (−4,1) could not have been queried either.
-/
namespace LangtonsAnt.Pigment.Lumen
open Inlet
set_option maxHeartbeats 810000
variable {s : State} {p : Point} {n i : Nat}

theorem first_lane (a : Arrival s (n+3)) (y : weight p= -1) (u : p≠(-1,0)) :
    (run s (n+3)).board p=false := by
  rw [board_unchanged_of_avoids]
  · exact a.clean p (by omega)
  intro i l e
  by_cases h : i=n+2
  · rw [h,a.back_one.1] at e;exact u e.symm
  have q := a.one (i:=i) (by omega)
  rw [e,y] at q;omega

theorem gap_lane (a : Arrival s (n+3)) (y : weight p= -2) (u : p≠(-1,-1))
    (w : (run s (n+3)).board p=false) :
    ∀ i<n+3, (run s i).pos≠p := by
  have q : p≠(-1,0) := by intro c;rw [c] at y;contradiction
  rw [other (by rw [a.back_one.1];exact q),other (by rw [a.back_two.1];exact u)] at w
  intro i l e
  by_cases h : i=n+2
  · rw [h,a.back_one.1] at e;exact q e.symm
  by_cases k : i=n+1
  · rw [k,a.back_two.1] at e;exact u e.symm
  have b := (a.ink (m:=n+1) (by omega) y).mpr ⟨i,by omega,e⟩
  rw [b] at w;contradiction

theorem hole (a : Arrival s (n+3)) (b : weight s.pos< -3) (v : s.board (-4,1)=false)
    (w : (run s (n+3)).board (-4,2)=false) (e : (run s (n+3)).board (-3,1)=false) :
    (run s (n+3)).board (-4,1)=false := by
  have l := gap_lane a (p:=(-4,2)) (by decide) (by decide) w
  have r := gap_lane a (p:=(-3,1)) (by decide) (by decide) e
  rw [board_unchanged_of_avoids]
  · exact v
  intro i h x
  obtain ⟨j,⟨y,p⟩,d⟩ := exists_first_nat
    (fun j => j<n+3 ∧ (run s j).pos=(-4,1)) ⟨i,h,x⟩
  have z : readColor s j=false := by
    unfold readColor
    rw [p,board_unchanged_of_avoids]
    · exact v
    exact fun k m q => d k m ⟨by omega,q⟩
  have t : j+1<n+3 := by
    have f : j≠n+2 := by intro k;rw [k,a.back_one.1] at p;contradiction
    omega
  cases j with
  | zero => rw [run_zero] at p;rw [p] at b;exact (by decide : ¬weight (-4,1)< -3) b
  | succ j =>
    have u := a.parity (j+1)
    unfold axisParity at u
    rw [p] at u
    have m := move_into s j
    rw [p] at m
    cases k : (run s (j+1)).dir with
    | east => rw [k] at u;contradiction
    | west => rw [k] at u;contradiction
    | north =>
      apply r _ t
      rw [←move_into s (j+1),←turn_into,p,k,z];rfl
    | south =>
      apply l j (by omega)
      rw [k] at m
      simp only [move,Prod.mk.injEq] at m
      apply Prod.ext <;> simp only <;> omega

#print axioms first_lane
#print axioms gap_lane
#print axioms hole
end LangtonsAnt.Pigment.Lumen
