import TilesSync
import TilesData

/-!
# The degree is exactly the number of allowed black sites

For fixed C, the length of the exact prefix dictionary is Θ_C(n^C).
Even single-ray starts, all of which agree with the same highway
from a common time onward, attain the lower growth rate.
-/
namespace LangtonsAnt.Pigment.Tiles
open Gloss
set_option maxHeartbeats 0
variable {n m r C : Nat}

theorem synchronized_exact (h : 11953+104*m+444*C≤n) :
    (synchronized n m C).Nodup ∧ (synchronized n m C).length=choose m C ∧
      ∀ t∈synchronized n m C, ∃ f : FiniteState, Witness n m C t f :=
  synchronized_spec checked h

theorem spread (h : 11953+104*m+444*C≤n) :
    volume m C≤(dictionary n C).length := attain checked h

theorem degree_lower (h : 11953+104*(r*C)+444*C≤n) :
    r^C≤(dictionary n C).length :=
  Nat.le_trans (Gloss.lower (Nat.le_refl (r*C))) (spread h)

theorem scaling (c : 0<C) (l : 2*(11953+548*C)≤n) :
    ∃ r, 11953+104*(r*C)+444*C≤n ∧ n≤(208*C)*r := by
  let a := n-(11953+444*C)
  let b := 104*C
  have z : 0<b := by unfold b; omega
  let r := a/b
  have u : b*r≤a := Nat.mul_div_le a b
  have v : a<b*r+b := by
    have q := Nat.div_add_mod a b
    have j := Nat.mod_lt a z
    unfold r
    omega
  have e : 104*(r*C)=b*r := by
    unfold b
    rw [Nat.mul_comm r C,Nat.mul_assoc]
  have g : (208*C)*r=2*(b*r) := by
    unfold b
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
  refine ⟨r,?_⟩
  rw [e,g]
  unfold a b at *
  omega

theorem polynomial_exact (c : 0<C) (l : 2*(11953+548*C)≤n) :
    n^C≤(208*C)^C*(dictionary n C).length ∧
    (dictionary n C).length≤(n+1)^C := by
  obtain ⟨r,h,g⟩ := scaling c l
  refine ⟨Nat.le_trans (Nat.pow_le_pow_left g C) ?_,polynomial _ _⟩
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (degree_lower h)

theorem zero (n : Nat) : (dictionary n 0).length=1 := by
  let f : FiniteState := ⟨[],(0,0),.north⟩
  have a := List.length_pos_of_mem (completeness f (Nat.le_refl 0) n)
  have b := polynomial n 0
  simp only [Nat.pow_zero] at b
  omega

theorem exponential (h : 11953+548*m≤n) :
    2^m≤(dictionary n m).length := by
  have q := spread (m:=m) (C:=m) (n:=n) (by omega)
  rwa [full (Nat.le_refl m)] at q

theorem synchronized_exponential (h : 11953+652*m≤n) :
    (synchronized n (2*m) m).Nodup ∧ 2^m≤(synchronized n (2*m) m).length ∧
      ∀ t∈synchronized n (2*m) m, ∃ f : FiniteState, Witness n (2*m) m t f := by
  obtain ⟨a,b,c⟩ := synchronized_exact (n:=n) (m:=2*m) (C:=m) (by omega)
  exact ⟨a,by rw [b];exact power (Nat.le_refl _),c⟩

#print axioms synchronized_exact
#print axioms spread
#print axioms degree_lower
#print axioms polynomial_exact
#print axioms zero
#print axioms exponential
#print axioms synchronized_exponential
end LangtonsAnt.Pigment.Tiles
