import MooringOptima

/-!
# Recover the strongest cost at a given active count

The two sides of an interval may use different supporting
lines. The phase debit is applied once after addition.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

theorem line_rate (a : FreshBill) (l : Line b d) : Rate b d :=
  a.recover b d (fun n => l.support n)

theorem right_bill (a : FreshBill) (m : i≤N) :
    tariff (gain s i) ((front s N).length+1)≤flux s s.pos.1 N :=
  cap.mpr fun _ _ l => (line_rate a l).frontier m

theorem single (a : FreshBill) (h : Below Prod.fst s N) :
    fee (gain s N)≤flux s s.pos.1 N := by
  have e : tariff (gain s N) 1≤flux s s.pos.1 N := by
    apply cap.mpr
    intro b d l
    rw [Nat.mul_one]
    exact (line_rate a l).clean h
  have f := (exact_iff [gain s N]).mpr (by
    obtain ⟨b,d,l,z,_⟩ := tangent (gain s N)
    exact ⟨b,d,l,by simpa using z⟩)
  simp only [List.length_singleton,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Nat.add_zero] at f
  exact Nat.le_trans (Nat.le_of_eq f) e

theorem joint_bill (a : FreshBill) (m : i≤N) (n : j≤N) :
    4*(tariff (gain s i) ((front s N).length+1)+
      tariff (gain (back s) j) ((front (back s) N).length+1)) + phase s ≤
    N+2*(x s N-s.pos.1).natAbs+phase (run s N) := by
  rw [←joint]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
    (right_bill a m) (right_bill a n))) (Nat.le_refl _)

#print axioms line_rate
#print axioms right_bill
#print axioms single
#print axioms joint_bill
end LangtonsAnt.Foreland.Mooring
