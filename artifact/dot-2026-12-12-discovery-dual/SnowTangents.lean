import SnowEnvelope

/-!
# Discrete support of the spiral witness family

The key bound is j r ≤ B + j² for every j. At the two adjacent
tangents j=k,k+1, both equalities hold for r=2k+1, B=k(k+1).
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Dual

variable {B r k d u v w x : Nat}

private theorem square (u v : Nat) : 2*(u*v)≤u*u+v*v := by
  rcases Nat.le_total u v with hl|hl
  · have hg := Nat.mul_le_mul_right (v-u) hl
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm v u] at hg
    have := Nat.mul_le_mul_left u hl
    have := Nat.mul_le_mul_left v hl
    rw [Nat.mul_comm v u] at this
    omega
  · have hg := Nat.mul_le_mul_right (u-v) hl
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm v u] at hg
    have := Nat.mul_le_mul_left u hl
    have := Nat.mul_le_mul_left v hl
    rw [Nat.mul_comm v u] at this
    omega

theorem tangent (h : r*r≤4*B+1) (j : Nat) : j*r≤B+j*j := by
  have hs := square (2*j) r
  rw [Nat.mul_assoc 2 j r,Nat.mul_assoc 2 j (2*j),Nat.mul_left_comm j 2] at hs
  omega

private theorem crossed (hu : u≤v) (hw : w≤x) : u*x+v*w≤v*x+u*w := by
  have h := Nat.mul_le_mul_right (x-w) hu
  rw [Nat.mul_sub,Nat.mul_sub] at h
  have := Nat.mul_le_mul_left u hw
  have := Nat.mul_le_mul_left v hw
  omega

private theorem lower (h : r*r≤4*B+1) :
    k*r+k*(k+1)≤B+k*(2*k+1) := by
  have := tangent h k
  rw [Nat.mul_succ k k,Nat.mul_succ k (2*k),Nat.mul_left_comm k 2]
  omega

private theorem upper (h : r*r≤4*B+1) :
    (k+1)*r+k*(k+1)≤B+(k+1)*(2*k+1) := by
  have := tangent h (k+1)
  rw [Nat.mul_succ (k+1) k,Nat.mul_comm (k+1) k] at this
  rw [Nat.mul_succ (k+1) (2*k),Nat.mul_left_comm (k+1) 2,Nat.mul_comm (k+1) k]
  omega

theorem maximize (h : r*r≤4*B+1) (hl : d*k≤u) (hu : u≤d*(k+1)) :
    u*r+d*(k*(k+1))≤d*B+u*(2*k+1) := by
  rcases Nat.le_total r (2*k+1) with hr|hr
  · have hs := Nat.mul_le_mul_left d (lower (k:=k) h)
    rw [Nat.mul_add,Nat.mul_add d B] at hs
    have hc := crossed hl hr
    rw [Nat.mul_assoc d k (2*k+1),Nat.mul_assoc d k r] at hc
    omega
  · have hs := Nat.mul_le_mul_left d (upper (k:=k) h)
    rw [Nat.mul_add,Nat.mul_add d B] at hs
    have hc := crossed hu hr
    rw [Nat.mul_assoc d (k+1) r,Nat.mul_assoc d (k+1) (2*k+1)] at hc
    omega

theorem touches (k : Nat) : (2*k+1)*(2*k+1)=4*(k*(k+1))+1 := by
  rw [Nat.mul_succ (2*k+1) (2*k),Nat.add_mul (2*k) 1,Nat.one_mul,
    Nat.mul_assoc 2 k (2*k),Nat.mul_left_comm k 2,Nat.mul_succ k k]
  omega

theorem witness (k : Nat) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=k*(k+1) ∧
      Survey.reach f.toState (2*(k*(k+1))+3+(2*k+1))=2*(k*(k+1))+3+(2*k+1) := by
  obtain ⟨f,hd,hb,_,_,hv,_⟩ := exact_marks (Nat.le_of_eq (touches k))
  exact ⟨f,hd,hb,hv⟩

#print axioms tangent
#print axioms maximize
#print axioms touches
#print axioms witness
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Dual
