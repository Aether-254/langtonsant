import QuietHuePascal

/-!
# Relations between neighboring Pascal centers

The ratio is expressed as an integer identity, avoiding division
and any real asymptotics. No library of special functions is used.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePoly
open HuePascal (choose center mirror)

theorem raise (n k : Nat) : (k+1)*choose (n+1) (k+1)=(n+1)*choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have hh := ih 0
      rw [HuePascal.left,choose]
      simp [HuePascal.left] at hh ⊢
      omega
    | succ k =>
      rw [choose]
      have h := ih k
      have g := ih (k+1)
      have e : choose (n+1) (k+1)=choose n k+choose n (k+1) := by rw [choose]
      grind

theorem balance (k : Nat) : choose (2*k+1) (k+1)=choose (2*k+1) k :=
  mirror (by omega)

theorem advance (k : Nat) : (k+1)*center (2*k+1)=(2*k+1)*center (2*k) := by
  unfold center
  rw [show (2*k+1)/2=k by omega,show 2*k/2=k by omega,←balance k,raise]

theorem doubles (k : Nat) : center (2*(k+1))=2*center (2*k+1) := by
  unfold center
  rw [show 2*(k+1)/2=k+1 by omega,show (2*k+1)/2=k by omega,
    show 2*(k+1)=2*k+1+1 by omega,choose,balance]
  omega

theorem recycle (k : Nat) :
    (k+1)*center (2*(k+1))=2*(2*k+1)*center (2*k) := by
  rw [doubles, Nat.mul_left_comm,advance,Nat.mul_assoc]

end LangtonsAnt.BlackCountBound.Sluice.HuePoly
