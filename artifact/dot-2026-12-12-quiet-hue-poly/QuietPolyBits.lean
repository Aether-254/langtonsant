import QuietPolyBound

/-!
# A uniform fixed-width code with logarithmic savings

The parameter counts transitions, not snapshots. The same code
is used for all snapshots, with no restriction on board support.
Natural subtraction is used for the small-length cases.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HuePoly
open RankUnion (origin)
open HuePascal (cap)
open HueDecode (counts)
open XorArea (support)

def depth (n : Nat) := (n+2).log2

def bits (n : Nat) := n-(2*depth n-3)

theorem dyadic (n : Nat) : 2^depth n≤n+2 ∧ n+2<2*(2^depth n) := by
  have hh : n+2≠0 := by omega
  constructor
  · by_cases hp : n+2<2^depth n
    · have ht := (Nat.log2_lt hh).mpr hp
      unfold depth at ht
      omega
    omega
  have ht := (Nat.log2_lt hh).mp (Nat.lt_succ_self (depth n))
  rw [Nat.pow_succ] at ht
  omega

theorem sufficient {n d : Nat} (h : 7*2^d≤(n+2)^2) : cap n≤2^(n-d) := by
  apply Nat.le_of_mul_le_mul_left (c:=7*2^d) _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  calc
    _ ≤ (n+2)^2*cap n := Nat.mul_le_mul_right _ h
    _ ≤ 7*2^n := upper n
    _ ≤ 7*2^(d+(n-d)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 7*2^d*2^(n-d) := by rw [Nat.pow_add,Nat.mul_assoc]

theorem allocation (n : Nat) : cap n≤2^bits n := by
  by_cases hz : n=0
  · subst n
    decide
  apply sufficient
  by_cases hh : 3≤2*depth n
  · calc
      _ ≤ 2^(2*depth n-3)*2^3 := by omega
      _ = 2^(2*depth n) := by rw [←Nat.pow_add,Nat.sub_add_cancel hh]
      _ = (2^depth n)^2 := by rw [Nat.mul_comm 2 (depth n),Nat.pow_mul]
      _ ≤ (n+2)^2 := Nat.pow_le_pow_left (dyadic n).1 2
  rw [show 2*depth n-3=0 by omega]
  exact Nat.le_trans (show 7*2^0≤3^2 by decide) (Nat.pow_le_pow_left (by omega) 2)

theorem code (s : State) (a n : Nat) :
    ∃ v<2^bits n, ∀ i, a≤i → i≤a+n →
      HueBallot.answer (origin s) (counts s a) (counts s (a+n)) a n v i=
        (support s i).length := by
  obtain ⟨v,hv,he⟩ := HuePascal.code s a n
  exact ⟨v,Nat.lt_of_lt_of_le hv (allocation n),he⟩

theorem capacity (a n : Nat) : HueEight.Capacity a (a+n) (2^bits n) :=
  (HuePascal.capacity a n).mono (allocation n)

end LangtonsAnt.BlackCountBound.Sluice.HuePoly
