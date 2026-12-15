import TallyScreen

/-!
# Finite bases for the sharpness witnesses

It suffices to build examples for radii three through seven and
caps twelve through twenty. The selected critical cell advances by
(2,−2) when the radius goes up by two, adding a whole block to the
deadline. A cap of twenty already admits every required example.
-/
namespace LangtonsAnt.Pigment.Tally
open Dial Seal Fuse SpanRay Pocket
set_option maxHeartbeats 0
variable {R C : Nat}

theorem cap_clip (a : 3≤R) (b : 20≤C) : toll R C=toll R 20 := by
  rw [wide a (by omega),wide a (by decide)]
  have e : even R C=even R 20 := by
    unfold even
    simp only [ite_eq_right (show ¬C≤12 by omega),ite_eq_right (show ¬C≤13 by omega),
      ite_eq_right (show ¬C≤15 by omega),ite_eq_right (show ¬C≤16 by omega)]
    rfl
  have o : odd R C=odd R 20 := by
    unfold odd
    simp only [ite_eq_right (show ¬C≤12 by omega),ite_eq_right (show ¬C≤13 by omega),
      ite_eq_right (show ¬C≤19 by omega)]
    rfl
  rw [o,e]

theorem lift (a : 6≤R) (b : 12≤C) : toll (R+2) C=toll R C+104 := by
  have e : even (R+2) C=even R C := by
    unfold even
    rw [ite_eq_right (show ¬R+2≤4 by omega),ite_eq_right (show ¬R≤4 by omega)]
  have o : odd (R+2) C=odd R C := by
    unfold odd
    rw [ite_eq_right (show ¬R+2≤3 by omega),ite_eq_right (show ¬R≤3 by omega),
      ite_eq_right (show ¬R+2≤5 by omega),ite_eq_right (show ¬R≤5 by omega)]
  have t := baseline (by omega : 3≤R) b
  rw [wide (by omega) b] at t
  rw [wide (by omega) b,wide (by omega) b,e,o,show (R+2)%2=R%2 by omega]
  omega

def Leads (j : Fin 104) : Prop :=
  hue j.val=false ∧ ∀ u : Fin 104,
    weight (point u)=weight (point j) → (point u).1%2=(point j).1%2 →
      (point u).1<(point j).1 ∨ ((point u).1=(point j).1 ∧ j.val≤u.val)

structure Shot where
  start : Fin 104
  mark : Fin 104
  block : Nat

def Wins (R C : Nat) (s : Shot) : Prop :=
  let i := s.start
  let j := s.mark
  capacity i≤R ∧ count i<C ∧ Leads j ∧ Near (point i) R (shift s.block (point j)) ∧
    104*s.block+j.val+1=i.val+toll R C

theorem Wins.advance {s : Shot} (w : Wins R C s) (a : 6≤R) (b : 12≤C) :
    Wins (R+2) C {s with block:=s.block+1} := by
  obtain ⟨r,c,d,m,t⟩ := w
  refine ⟨by simp only;omega,c,d,?_,?_⟩
  · simp only [Near,shift] at m ⊢
    omega
  simp only [lift a b]
  omega

theorem Wins.raise {s : Shot} (w : Wins R 20 s) (a : 3≤R) (b : 20≤C) : Wins R C s := by
  obtain ⟨r,c,d,m,t⟩ := w
  exact ⟨r,by omega,d,m,by rw [cap_clip a b];exact t⟩

#print axioms cap_clip
#print axioms lift
#print axioms Wins.advance
#print axioms Wins.raise
end LangtonsAnt.Pigment.Tally
