import AtollTariff

/-! # The exact residual list for the two directional price tables -/
namespace LangtonsAnt.OddTransit.Atoll

def casesLeft (e m : Nat) (z : Bool) (f n : Nat) (w : Bool) : Prop :=
    (e=0 ∧ m=2 ∧ z=true ∧ f=2 ∧ n=2 ∧ w=false) ∨
    (e=1 ∧ m=1 ∧ z=true ∧ f=0 ∧ n=0 ∧ w=false) ∨
    (e=1 ∧ m=2 ∧ z=false ∧ f=1 ∧ n=1 ∧ w=false) ∨
    (e=1 ∧ m=2 ∧ z=false ∧ f=2 ∧ n=2 ∧ w=false) ∨
    (e=2 ∧ m=1 ∧ z=true ∧ f=0 ∧ n=0 ∧ w=true) ∨
    (e=2 ∧ m=2 ∧ z=false ∧ f=0 ∧ n=1 ∧ w=false) ∨
    (e=2 ∧ m=2 ∧ z=false ∧ f=0 ∧ n=2 ∧ w=true) ∨
    (e=2 ∧ m=2 ∧ z=false ∧ f=1 ∧ n=2 ∧ w=false)

instance (e m : Nat) (z : Bool) (f n : Nat) (w : Bool) : Decidable (casesLeft e m z f n w) := by
  unfold casesLeft
  infer_instance

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2000000 in
theorem deficit : ∀ e f : Fin 4, ∀ m n : Fin 3, ∀ z w : Bool,
    26 ≤ Ray.fee e m z + Ray.fee f n w →
    16 ≤ Tide.fee e m z + Tide.fee f n w →
    11 ≤ Gulf.fee true e m z + Gulf.fee false f n w →
    gate e m z f n w → ¬crowded e m z → ¬crowded f n w →
    fee true e m z + fee false f n w < 17 →
    casesLeft e m z f n w := by decide +kernel

end LangtonsAnt.OddTransit.Atoll
