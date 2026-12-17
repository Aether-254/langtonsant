import MooringCuts

/-!
# The actual position-sensitive crossing price

The computed invoice is a lower bound on the actual flux,
not a computation of the flux. The tariff is in turn a lower
bound on this position-sensitive invoice.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def invoice (s : State) (N r : Nat) := ((gaps s N r).map fee).sum

theorem stretches (s : State) (N r : Nat) :
    Split r (gaps s N r).length (gaps s N r) :=
  ⟨extent _ _ _,rfl,(scanned _ _ _ _).positive⟩

theorem floor (s : State) (N r : Nat) :
    tariff r (gaps s N r).length≤invoice s N r :=
  (minimum (stretches s N r).valid).2 _ (stretches s N r)

theorem exact_bill (a : FreshBill) (m : i≤N) {r : Nat} (v : r≤gain s i) :
    invoice s N r≤flux s s.pos.1 N := by
  have p : Chain s N s.pos.1 (gaps s N r) := scanned _ _ _ _
  exact p.from_head a m (by rw [(stretches s N r).1];exact v)

theorem at_peak (a : FreshBill) (v : ∀ k≤N, x s k≤x s i) (m : i≤N) :
    let r := gain s i
    let k := if r=0 then 0 else (front s N).length+1
    Split r k (gaps s N r) ∧
    tariff r k ≤ invoice s N r ∧ invoice s N r ≤ flux s s.pos.1 N := by
  dsimp only
  rw [←pieces v m]
  exact ⟨stretches _ _ _,floor _ _ _,exact_bill a m (Nat.le_refl _)⟩

theorem meets (s : State) (N r : Nat) :
    invoice s N r=tariff r (gaps s N r).length ↔
      ∃ b d, Line b d ∧ ∀ k∈gaps s N r, b*k=fee k+d := by
  have p := exact_iff (gaps s N r)
  rw [(stretches _ _ _).1] at p
  exact p

theorem simultaneous (a : FreshBill) (m : i≤N) (n : j≤N) :
    4*(invoice s N (gain s i)+invoice (back s) N (gain (back s) j))+phase s≤
      N+2*(x s N-s.pos.1).natAbs+phase (run s N) := by
  rw [←joint]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
    (exact_bill a m (Nat.le_refl _)) (exact_bill a n (Nat.le_refl _)))) (Nat.le_refl _)

#print axioms stretches
#print axioms floor
#print axioms exact_bill
#print axioms at_peak
#print axioms meets
#print axioms simultaneous
end LangtonsAnt.Foreland.Mooring
