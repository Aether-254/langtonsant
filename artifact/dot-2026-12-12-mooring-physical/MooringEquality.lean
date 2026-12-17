import MooringLedger

/-!
# When the joint tariff could be physically sharp

Equal arithmetic charges do not imply equality of the
traffic. Both sides must additionally exhaust their actual
outward flux budgets.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def Perfect (s : State) (N r : Nat) :=
  (∃ b d, Line b d ∧ ∀ k∈gaps s N r, b*k=fee k+d) ∧ invoice s N r=flux s s.pos.1 N

def quota (s : State) (N r : Nat) := tariff r (gaps s N r).length

theorem part_perfect (a : FreshBill) (m : i≤N) :
    quota s N (gain s i) = flux s s.pos.1 N ↔ Perfect s N (gain s i) := by
  have v := floor s N (gain s i)
  have z := exact_bill (s:=s) a m (Nat.le_refl _)
  unfold Perfect quota
  rw [←meets]
  omega

theorem quota_le (a : FreshBill) (m : i≤N) :
    quota s N (gain s i) ≤ flux s s.pos.1 N :=
  Nat.le_trans (floor _ _ _) (exact_bill a m (Nat.le_refl _))

theorem equality (a : FreshBill) (m : i≤N) (n : j≤N) :
    4*(quota s N (gain s i)+quota (back s) N (gain (back s) j))+phase s =
      N+2*(x s N-s.pos.1).natAbs+phase (run s N) ↔
    Perfect s N (gain s i) ∧ Perfect (back s) N (gain (back s) j) := by
  rw [←joint,←part_perfect a m,←part_perfect a n]
  have y := quota_le (s:=s) a m
  have z := quota_le (s:=back s) a n
  omega

#print axioms part_perfect
#print axioms quota_le
#print axioms equality
end LangtonsAnt.Foreland.Mooring
