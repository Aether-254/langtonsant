import SnowTwinSplice

/-!
# Balanced arms: a quadratic family of all-fresh witnesses

The one-step seam is used for odd excess D=n−2B. At even D
there is no seam and the first prefix coil saves k marks.
The sufficient condition D² ≤ 8B+2D is not claimed necessary
for arbitrary realizable pairs.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin
open Ink Survey

variable {B D a : Nat}

theorem double_sq (k : Nat) : (2*k)*(2*k)=4*(k*k) := by
  rw [Nat.mul_assoc 2 k (2*k),Nat.mul_left_comm k 2]
  omega

theorem plus_sq (k : Nat) : (2*k+1)*(2*k+1)=4*(k*k)+4*k+1 := by
  rw [Nat.mul_succ,Nat.add_mul,Nat.one_mul,double_sq]
  omega

private theorem next_sq (k : Nat) : (k+1)*(k+1)=k*k+2*k+1 := by
  rw [Nat.mul_succ,Nat.succ_mul]
  omega

theorem balanced_odd (h : a*a≤2*B) : Witness B (2*B+2*a+1) := by
  let k := a/2
  have hp : a=2*k ∨ a=2*k+1 := by unfold k;omega
  rcases hp with he|he
  · rw [he,double_sq] at h
    rw [show a=k+k by omega]
    exact odd (by omega)
  · rw [he,plus_sq] at h
    rw [show a=k+1+k by omega]
    exact odd (by rw [next_sq];omega)

theorem balanced_even (h : a*a≤2*B+a) : Witness B (2*B+2*a) := by
  let k := a/2
  have hp : a=2*k ∨ a=2*k+1 := by unfold k;omega
  rcases hp with he|he
  · rw [he,double_sq] at h
    rw [show a=k+k by omega]
    exact even (by omega)
  · rw [he,plus_sq] at h
    rw [show a=k+1+k by omega]
    exact even (by rw [next_sq];omega)

theorem balanced (h : D*D≤8*B+2*D) : Witness B (2*B+D) := by
  let a := D/2
  have hp : D=2*a ∨ D=2*a+1 := by unfold a;omega
  rcases hp with he|he
  · rw [he,double_sq] at h
    rw [he]
    exact balanced_even (by omega)
  · rw [he,plus_sq] at h
    rw [he,←Nat.add_assoc]
    exact balanced_odd (by omega)

theorem realized (h : D*D≤8*B+2*D) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      (∀ p∈f.black, Seen f.toState (2*B+D) p) ∧
      (∀ i, i<2*B+D → First f.toState i) ∧
      reach f.toState (2*B+D)=2*B+D ∧ white f.toState (2*B+D)=B+D := by
  obtain ⟨f,hd,hb,hu,hf,hv,hw⟩ := balanced h
  exact ⟨f,hd,hb,hu,hf,hv,by omega⟩

#print axioms balanced_odd
#print axioms balanced_even
#print axioms balanced
#print axioms realized
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin
