import Init

/-!
# Reduction of support lines to one congruence class

For a profile point (P,W) above the line P = 6W+40, with P divisible
by four and W even, only exact contacts can lie below the parallel
through (104,10). Parameterize contacts by W = 10+2n, P = 100+12n.
-/
namespace LangtonsAnt.RankPorts.TwinWall.Shoal
variable {A B C W P : Int} {n : Nat}

/-- The candidate intercept at the standard seed. -/
def base (A B : Int) := 104*B-10*A

/-- The intercept at a point on the lower parallel. -/
def contact (A B : Int) (n : Nat) := 100*B-10*A+2*((6*B-A)*(n:Int))

theorem contact_iff :
    A*(10+2*(n:Int))+C ≤ B*(100+12*(n:Int)) ↔ C ≤ contact A B n := by
  unfold contact
  rw [Int.mul_add,Int.mul_add B,← Int.mul_assoc A,← Int.mul_assoc B,
    Int.sub_mul,Int.mul_assoc 6 B,Int.mul_comm A 2,Int.mul_comm B 12,
    Int.mul_assoc 2 A,Int.mul_assoc 12 B]
  omega

theorem contact_mono (hs : A≤6*B) {m : Nat} (h : m≤n) :
    contact A B m ≤ contact A B n := by
  have := Int.mul_le_mul_of_nonneg_left (show (m:Int)≤n by omega)
    (show 0≤6*B-A by omega)
  unfold contact
  omega

theorem base_contact : base A B ≤ contact A B n ↔ 2*B ≤ (6*B-A)*(n:Int) := by
  unfold base contact
  omega

theorem away (ha : 0≤A) (hb : 0≤B) (hs : A≤6*B) (hc : C≤base A B)
    (hp : 104≤P) (hw : 6*W+44≤P) : A*W+C ≤ B*P := by
  unfold base at hc
  by_cases he : W≤10
  · have := Int.mul_le_mul_of_nonneg_left he ha
    have := Int.mul_le_mul_of_nonneg_left hp hb
    omega
  · have h := Int.mul_le_mul_of_nonneg_right hs (show 0≤W-10 by omega)
    have g := Int.mul_le_mul_of_nonneg_left (show 6*(W-10)≤P-104 by omega) hb
    rw [Int.mul_comm 6 B,Int.mul_assoc] at h
    rw [Int.mul_sub A] at h
    rw [Int.mul_sub B P 104] at g
    omega

theorem contact_index (hp : P=104 ∨ 136≤P)
    (h₀ : P=104 → W=10) (hw : W%2=0) (h : P=6*W+40) :
    ∃ n : Nat, 3≤n ∧ P=100+12*(n:Int) ∧ W=10+2*(n:Int) := by
  refine ⟨((W-10)/2).toNat,?_⟩
  omega

theorem finite (hs : A<6*B) (he : (6*B-A)*(n:Int)<2*B) : (n:Int)<2*B := by
  have h := Int.mul_le_mul_of_nonneg_right (show 1≤6*B-A by omega)
    (show 0≤(n:Int) by omega)
  omega

end LangtonsAnt.RankPorts.TwinWall.Shoal
