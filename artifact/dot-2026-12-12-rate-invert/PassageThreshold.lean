import PassageInvert

/-!
# A smaller sufficient time threshold

At every depth k the power (8k+2)^(2^(k−1)) suffices for the per-side
coefficient 4k or the joint coefficient 4k−2.
-/
namespace LangtonsAnt.FinitePassage
open Catalogue

def depthThreshold (k : Nat) : Nat := (8*k+2)^(2^(k-1))

theorem scaled_loss {N k : Nat} (hn : depthThreshold k≤N) :
    8*k*deficit N k≤N := by
  have h := deficit_scale (a := 8*k+2) (k := k) (by omega) hn
  rw [Nat.add_sub_cancel] at h;exact h

private theorem strict_loss {r N k : Nat} (hn : depthThreshold k≤N)
    (hf : N<4*k*r) : 2*deficit N k<r := by
  have hl := Nat.lt_of_le_of_lt (scaled_loss hn) hf
  have he : 8*k*deficit N k = 4*k*(2*deficit N k) := by
    rw [show 8=4*2 by decide];ac_rfl
  rw [he] at hl
  exact Nat.lt_of_mul_lt_mul_left hl

theorem threshold_one {r N k : Nat} (hn : depthThreshold k≤N)
    (h : (4*k+2)*r≤N+1+4*deficit N k) : 4*k*r≤N := by
  by_cases he : N<4*k*r
  · have hl := strict_loss hn he
    rw [Nat.add_mul] at h
    omega
  omega

theorem threshold_pair {r N k : Nat} (hn : depthThreshold k≤N)
    (h : (4*k+2)*r≤N+1+8*deficit N k) : (4*k-2)*r≤N := by
  by_cases hk : k=0
  · simp [hk]
  have ht := Nat.mul_le_mul_right r (show 2≤4*k by omega)
  rw [Nat.add_mul] at h
  rw [Nat.mul_sub_right_distrib]
  by_cases he : N<4*k*r
  · have hl := strict_loss hn he;omega
  omega

theorem scaled_reach {s : State} {A : Int} {i N k : Nat}
    (h : FreshSide s A) (hn : ¬Witnessed s N) (hi : i≤N)
    (hk : depthThreshold k≤N) : 4*k*reach s A i≤N :=
  threshold_one hk (tree_reach h hn hi k)

theorem scaled_opposite {s : State} {A B : Int} {i j N k : Nat}
    (he : FreshSide s A) (hw : FreshSide (rotateState .south s) B)
    (hn : ¬Witnessed s N) (hi : i≤N) (hj : j≤N) (hk : depthThreshold k≤N) :
    (4*k-2)*(reach s A i+reach (rotateState .south s) B j)≤N :=
  threshold_pair hk (tree_opposite he hw hn hi hj k)

end LangtonsAnt.FinitePassage

#print axioms LangtonsAnt.FinitePassage.scaled_loss
#print axioms LangtonsAnt.FinitePassage.threshold_one
#print axioms LangtonsAnt.FinitePassage.threshold_pair
#print axioms LangtonsAnt.FinitePassage.scaled_reach
#print axioms LangtonsAnt.FinitePassage.scaled_opposite
