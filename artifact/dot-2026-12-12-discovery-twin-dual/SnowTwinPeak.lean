import SnowTwinFamily
import SnowDual

/-!
# Exact support of the two-arm witness family

Use a doubled price x (later x=2(q−p)). This lets us move
the supporting line to either adjacent integer slope without
any division. A peak has maximum xD−2dB on D²≤8B+2D.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Tariff

def tri (k : Nat) := k*(k+1)/2
def Peak (x d B D : Nat) : Prop :=
  D*D≤8*B+2*D ∧ ∀ i j, j*j≤8*i+2*j → x*j+d*(2*B)≤d*(2*i)+x*D

variable {B D k x d i j : Nat}

theorem twice (k : Nat) : 2*tri k=k*(k+1) := by
  have he : k*(k+1)%2=0 := by
    rw [Nat.mul_mod]
    have : k%2=0 ∨ (k+1)%2=0 := by omega
    rcases this with h|h <;> simp [h]
  unfold tri
  omega

theorem feasible : (D+1)*(D+1)≤8*B+2*(D+1) ↔ D*D≤4*(2*B)+1 := by
  rw [Nat.mul_succ (D+1) D,Nat.succ_mul D D]
  omega

theorem cusp (hl : d*k≤x) (hu : x≤d*(k+1)) :
    Peak x d (tri k) (2*k+2) := by
  change Peak x d (tri k) ((2*k+1)+1)
  constructor
  · rw [feasible,twice,Dual.touches]
    exact Nat.le_refl _
  intro i j hj
  have hr : (j-1)*(j-1)≤4*(2*i)+1 := by
    by_cases he : j=0
    · simp [he]
    apply feasible.mp
    rwa [Nat.sub_add_cancel (by omega : 1≤j)]
  have h := Dual.maximize hr hl hu
  have hg := Nat.mul_le_mul_left x (show j≤j-1+1 by omega)
  rw [Nat.mul_succ x (j-1)] at hg
  rw [twice,Nat.mul_succ x (2*k+1)]
  omega

theorem sample (k : Nat) : Witness (tri k) (2*tri k+(2*k+2)) :=
  balanced (cusp (d:=0) (x:=0) (k:=k) (by simp) (by simp)).1

theorem copeak (h : Peak x d i j) :
    Peak x d B D ↔ D*D≤8*B+2*D ∧ x*j+d*(2*B)=d*(2*i)+x*D := by
  constructor
  · intro g
    have := h.2 _ _ g.1
    have := g.2 _ _ h.1
    exact ⟨g.1,by omega⟩
  · rintro ⟨hf,he⟩
    refine ⟨hf,?_⟩
    intro l r hr
    have := h.2 l r hr
    omega

theorem ordered {y : Nat} (hl : x<y) (a : Peak x d B D) (b : Peak y d i j) :
    D≤j := by
  apply Nat.le_of_not_gt
  intro hg
  have := a.2 _ _ b.1
  have := b.2 _ _ a.1
  have ht := Nat.mul_lt_mul_of_pos_right hl (show 0<D-j by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at ht
  have := Nat.mul_le_mul_left x (Nat.le_of_lt hg)
  have := Nat.mul_le_mul_left y (Nat.le_of_lt hg)
  omega

theorem same (hd : 0<d) (a : Peak x d B D) (b : Peak x d i D) : B=i := by
  have h := ((copeak b).mp a).2
  have he : d*(2*B)=d*(2*i) := by omega
  have := Nat.eq_of_mul_eq_mul_left hd he
  omega

#print axioms twice
#print axioms feasible
#print axioms cusp
#print axioms sample
#print axioms copeak
#print axioms ordered
#print axioms same
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Tariff
