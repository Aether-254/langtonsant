import ForelandRestart

/-!
# The first new maximum after a low contact

If a later observed height exceeds the greatest prefix value,
find the first strict hit above that value. The entire old
prefix must precede it.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

theorem Slope.jump (g : Slope F) (s : State)
    (m : ∀ k≤i, height F s k≤h) (e : h<height F s N) :
    ∃ j, i<j ∧ j≤N ∧ height F s j=h+1 ∧ ∀ k<j, height F s k≤h := by
  obtain ⟨j,w,b⟩ := exists_first_nat (fun j => h<height F s j) ⟨N,e⟩
  have l : i<j := Nat.lt_of_not_ge fun t => Int.not_lt_of_ge (m j t) w
  have v : j≤N := Nat.le_of_not_lt fun t => b N t e
  have x (k : Nat) (u : k<j) := Int.le_of_not_gt (b k u)
  refine ⟨j,l,v,?_,x⟩
  have y := x (j-1) (by omega)
  have z := (g.one s (j-1)).1
  rw [show j-1+1=j by omega] at z
  omega

theorem scale (a : Nat) (x : h≤0) : (a:Int)*h≤0 :=
  Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg a) x

#print axioms Slope.jump
#print axioms scale
end LangtonsAnt.Foreland
