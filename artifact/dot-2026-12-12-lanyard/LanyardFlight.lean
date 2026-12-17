import LanyardPure
import LanyardDelta

/-!
# A finite train of forced Y advances

The ant need not move monotonically. Only the positions of
these successive first-east records advance at least two units
of chart Y per 28 updates, with nonincreasing even X changes.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

open Inlet Tack Palette
variable {f : FiniteState} {r : Direction} {p o q : Point} {x : Nat → Point}
  {t u v : Nat}

theorem Block.sky (z : Block f r τ x N) (l : j+n≤N) (a : Pure τ j n) :
    τ (j+n)=τ j+28*n ∧ X r (x (j+n))≤X r (x j) ∧
      (X r (x (j+n))-X r (x j))%2=0 ∧ Y r (x j)+2*n≤Y r (x (j+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have g := ih (by omega) (by intro i h b;exact a _ h (by omega))
    have v := z (j+n) (by omega)
    have h := a (j+n) (by omega) (by omega)
    have m := delta v h
    rw [←Nat.add_assoc]
    omega

#print axioms Block.sky
end LangtonsAnt.Pigment.Lanyard
