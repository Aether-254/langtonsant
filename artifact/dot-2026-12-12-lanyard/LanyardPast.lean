import LanyardVisible
import LanyardFinite

/-!
# Past-only semantics of the terminal cut and settled stretches

The roster and the last-cut allowance are insensitive to the
times assigned after the finite window.
-/
namespace LangtonsAnt.Pigment.Lanyard
set_option maxHeartbeats 760000
variable {τ : Nat → Nat} {i j m n N C : Nat}

variable {σ : Nat → Nat}

theorem Last.respect (h : Last τ N m) (a : Past τ σ N) :
    Last σ N m ∧ cut σ m=cut τ m ∧ misses σ m=misses τ m := by
  have b := a.prefix_eq h.1
  refine ⟨⟨by rw [b.1];exact h.1,?_⟩,b⟩
  apply Nat.lt_of_not_ge
  intro l
  have c := a.symm.prefix_eq l
  exact Nat.not_le_of_gt h.2 (by rw [c.1];exact l)

theorem Stretch.respect (h : Stretch τ j n) (b : cut τ (j+n)≤N)
    (a : Past τ σ N) : cut σ (j+n)≤N ∧ Stretch σ j n := by
  refine ⟨by rw [(a.prefix_eq b).1];exact b,?_⟩
  intro k l v
  have t := Nat.le_trans (cut_mono τ v) b
  have e := Nat.le_trans (cut_mono τ (Nat.le_of_lt v)) b
  rw [(a.prefix_eq e).1]
  exact (a.visible (i:=cut τ k) t).2.mpr (h _ l v)

#print axioms Last.respect
#print axioms Stretch.respect
end LangtonsAnt.Pigment.Lanyard
