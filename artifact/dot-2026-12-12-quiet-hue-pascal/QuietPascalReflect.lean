import QuietPascalRange

/-!
# Exact ballot correction

From the unrestricted binomial count subtract the walks which
would cross below zero. The proof uses the split at the first
sign and complementary indices at the floor, without needing
a formalized reflection map or an imported counting theorem.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePascal
open HueBallot (ways)

variable {x y m d : Nat}

theorem reflection (he : x+m=y+2*d) :
    ways x y m+choose m (y+d+1)=choose m d := by
  induction m generalizing x d with
  | zero =>
    cases d with
    | zero => simp [ways,choose,show x=y by omega]
    | succ d => simp [ways,choose,show x≠y by omega]
  | succ m ih =>
    cases d with
    | zero =>
      rw [uphill (by omega),beyond (by omega),left]
    | succ d =>
      have hu := ih (x:=x+1) (d:=d+1) (by omega)
      rw [ways,choose,choose]
      by_cases hx : x=0
      · have hm : choose m (y+(d+1))=choose m d := mirror (by omega)
        rw [ite_eq_left hx,hm]
        omega
      have hd := ih (x:=x-1) (d:=d) (by omega)
      rw [Nat.add_assoc y d 1] at hd
      rw [ite_eq_right hx]
      omega

def formula (x y m : Nat) :=
  let d := (x+m-y)/2
  if x+m=y+2*d then choose m d-choose m (y+d+1) else 0

theorem exact_ways (x y m : Nat) : ways x y m=formula x y m := by
  unfold formula
  dsimp only
  split
  · rename_i hh
    have := reflection (m:=m) (x:=x) hh
    omega
  rename_i hh
  by_cases hp : 0<ways x y m
  · have := admissible.mp hp
    omega
  omega

theorem binomial (x y m : Nat) : ways x y m≤choose m ((x+m-y)/2) := by
  rw [exact_ways]
  unfold formula
  dsimp only
  split <;> omega

theorem uniform (x y m : Nat) : ways x y m≤center m :=
  Nat.le_trans (binomial _ _ _) (maximum _ _)

theorem maximal (m : Nat) : ways m (m+m-2*(m/2)) m=center m := by
  have hh := reflection (x:=m) (y:=m+m-2*(m/2)) (m:=m) (d:=m/2) (by omega)
  rw [beyond (by omega),Nat.add_zero] at hh
  exact hh

end LangtonsAnt.BlackCountBound.Sluice.HuePascal
