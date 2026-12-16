import QuietPolyFloor

/-!
# The product of the four central-coefficient weights

Keeping the odd-row bonus removes the rounding loss when fewer
than four slots remain after the last complete clock cycle.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePoly
open HuePascal (stagger)

theorem one_extra (x : Nat) (hx : 16≤x) : (x+7)^4≤x^3*(x+56) := by
  obtain ⟨j,rfl⟩ : ∃ j, x=j+16 := ⟨x-16,by omega⟩
  have he : (j+16)^3*(j+16+56)=(j+16+7)^4+
      28*j^3+1050*j^2+10724*j+15071 := by grind
  omega

theorem two_extra (x : Nat) (hx : 16≤x) : (x+14)^4≤x^2*(x+56)^2 := by
  have he : (x+14)^2+28*x=x*(x+56)+196 := by grind
  have hh : (x+14)^2≤x*(x+56) := by omega
  rw [←Nat.mul_pow,show 4=2*2 by decide,Nat.pow_mul]
  exact Nat.pow_le_pow_left hh 2

theorem three_extra (x : Nat) (hx : 16≤x) : (x+21)^4≤x*(x+56)^3 := by
  have he : x*(x+56)^3+194481=(x+21)^4+84*x^3+6762*x^2+138572*x := by grind
  omega

theorem blended (x r : Nat) (hx : 16≤x) (hr : r≤3) :
    (x+7*r)^4≤x^(4-r)*(x+56)^r := by
  have hh : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases hh with rfl|rfl|rfl|rfl
  · simp
  · simpa using one_extra x hx
  · exact two_extra x hx
  · simpa using three_extra x hx

theorem weight_product (n : Nat) : (7*n+16)^4≤stagger weight n := by
  unfold stagger
  by_cases hh : (n/4)%2=0
  · rw [show weight (n/4)=28*(n/4)+16 by unfold weight;omega,
      show weight (n/4+1)=28*(n/4)+16+56 by unfold weight;omega,
      show 7*n+16=28*(n/4)+16+7*(n%4) by omega]
    exact blended _ _ (by omega) (by omega)
  rw [show weight (n/4+1)=weight (n/4) by unfold weight;omega,←Nat.pow_add,
    show 4-n%4+n%4=4 by omega]
  exact Nat.pow_le_pow_left (by unfold weight;omega) 4

end LangtonsAnt.BlackCountBound.Sluice.HuePoly
