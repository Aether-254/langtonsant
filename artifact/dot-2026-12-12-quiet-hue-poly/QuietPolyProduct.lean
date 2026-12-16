import QuietPolyWeight

/-!
# Products over the four channel lengths

Factor pointwise weight bounds before taking the square root.
For the lower estimate only an integral four-term arithmetic
mean/geometric mean inequality is needed.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePoly
open HuePascal (stagger braid center cap)
open HueDecode (Counts sum)
open HueBallot (product)

theorem pair (x y : Nat) : 4*x*y≤(x+y)^2 := by
  by_cases he : x≤y
  · obtain ⟨d,rfl⟩ : ∃ d, y=x+d := ⟨y-x,by omega⟩
    have hh : (x+(x+d))^2=4*x*(x+d)+d^2 := by grind
    omega
  obtain ⟨d,rfl⟩ : ∃ d, x=y+d := ⟨x-y,by omega⟩
  have hh : (y+d+y)^2=4*(y+d)*y+d^2 := by grind
  omega

theorem mean (x y z w : Nat) : 256*(x*y*z*w)≤(x+y+z+w)^4 := by
  calc
    _ = 16*((4*x*y)*(4*z*w)) := by grind
    _ ≤ 16*((x+y)^2*(z+w)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair _ _) (pair _ _))
    _ = (4*(x+y)*(z+w))^2 := by grind
    _ ≤ ((x+y+(z+w))^2)^2 := Nat.pow_le_pow_left (pair _ _) 2
    _ = (x+y+z+w)^4 := by rw [←Nat.pow_mul,←Nat.add_assoc]

theorem mean_product (A : Counts) : 256*product A≤sum A^4 :=
  mean _ _ _ _

theorem allowance_product (n : Nat) : 16*stagger allowance n≤(n+4)^4 := by
  let M := HueBallot.slots HueEight.clock0 0 n
  have hh : sum M=n := HueBallot.partition _ _ _
  have he : sum (fun C => allowance (M C))=2*(n+4) := by
    unfold sum at hh ⊢
    dsimp only [allowance]
    omega
  have hm := mean_product (fun C => allowance (M C))
  rw [he,Nat.mul_pow] at hm
  rw [←braid HueEight.clock0 0]
  change 16*product (fun C => allowance (M C))≤_
  omega

theorem combine (n : Nat) (f g : Nat → Nat) :
    stagger (fun m => f m*g m) n=stagger f n*stagger g n := by
  simp only [stagger,Nat.mul_pow]
  ac_rfl

theorem repeated (n : Nat) (f : Nat → Nat) :
    stagger (fun m => (f m)^2) n=(stagger f n)^2 := by
  simp only [Nat.pow_two,combine]

theorem constant (n x : Nat) : stagger (fun _ => x) n=x^4 := by
  rw [stagger,←Nat.pow_add,show 4-n%4+n%4=4 by omega]

theorem powers (n b : Nat) : stagger (fun m => b^m) n=b^n := by
  rw [←braid HueEight.clock0 0]
  simp only [product,←Nat.pow_add]
  exact congrArg (fun m => b^m) (HueBallot.partition HueEight.clock0 0 n)

theorem compare {f g : Nat → Nat} (n : Nat) (h : ∀ m, f m≤g m) :
    stagger f n≤stagger g n :=
  Nat.mul_le_mul (Nat.pow_le_pow_left (h _) _) (Nat.pow_le_pow_left (h _) _)

theorem top (n : Nat) : stagger weight n*(cap n)^2≤18^4*4^n := by
  have hh := compare n scalar
  rw [combine,repeated,combine,constant,powers] at hh
  exact hh

theorem bottom (n : Nat) : 4^n≤stagger allowance n*(cap n)^2 := by
  have hh := compare n floor
  rw [powers,combine,repeated] at hh
  exact hh

end LangtonsAnt.BlackCountBound.Sluice.HuePoly
