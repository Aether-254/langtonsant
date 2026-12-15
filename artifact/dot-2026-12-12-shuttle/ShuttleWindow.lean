import ShuttleClip
import ShuttleSeed

/-!
# Finite starts that reproduce the long oscillations

The bound below uses only the interval between two guaranteed
returns. No finite initial board is claimed to recur forever.
-/
namespace LangtonsAnt.Shuttle

def radius (n : Nat) := 4*n+10

theorem center (n : Nat) : (run seed (epoch n)).pos.2 = 0 :=
  congrArg Prod.snd (returns n).1

theorem envelope (n k : Nat) (hk : k ≤ epoch n) :
    Box (radius n) (run seed k).pos := by
  refine ⟨(five k).1,(five k).2,?_⟩
  induction n generalizing k with
  | zero =>
    change k ≤ 0 at hk
    rw [show k=0 by omega]
    change -(10:Int) ≤ 0 ∧ (0:Int) ≤ 10
    decide
  | succ n ih =>
    by_cases he : k ≤ epoch n
    · have hh := ih k he
      unfold radius at hh ⊢
      omega
    · have h₁ := motion (run seed (epoch n)) (k-epoch n)
      have h₂ := motion (run seed k) (epoch (n+1)-k)
      rw [← run_add,Nat.add_sub_of_le (by omega),center] at h₁
      rw [← run_add,Nat.add_sub_of_le hk,center] at h₂
      have hx := epoch_succ n
      unfold radius
      omega

def stage (n : Nat) := clip seed (radius n)

theorem stage_support (n : Nat) : FiniteSupport (stage n).board :=
  ⟨cells (radius n),clip_support seed (radius n)⟩

theorem stage_agrees (n k : Nat) (hk : k ≤ epoch n) :
    (run (stage n) k).pos = (run seed k).pos ∧
    (run (stage n) k).dir = (run seed k).dir := by
  have h := clip_same (s:=seed) (r:=radius n) (n:=k)
    (fun j hj => envelope n j (by omega))
  exact ⟨h.1,h.2.1⟩

theorem stage_box (n k : Nat) (hk : k ≤ epoch n) :
    Box (radius n) (run (stage n) k).pos := by
  rw [(stage_agrees n k hk).1]
  exact envelope n k hk

theorem epoch_mono {j n : Nat} (h : j ≤ n) : epoch j ≤ epoch n := by
  have hq := Nat.mul_le_mul (Nat.mul_le_mul_left 8 h) h
  unfold epoch
  omega

/-- The initial support fits a list of size 40n+105, and the
walk reproduces all n+1 guaranteed central poses within 8n²+48n
moves in 5 columns and 8n+21 rows. -/
theorem finite_laps (n : Nat) :
    (∃ xs : List Point, xs.length = 40*n+105 ∧
      ∀ p, (stage n).board p = true → p ∈ xs) ∧
    (∀ k, k ≤ 8*n*n+48*n → Box (4*n+10) (run (stage n) k).pos) ∧
    ∀ j, j ≤ n →
      (run (stage n) (8*j*j+48*j)).pos = (2,0) ∧
      (run (stage n) (8*j*j+48*j)).dir = .north := by
  refine ⟨⟨cells (radius n),?_,clip_support _ _⟩,stage_box n,?_⟩
  · rw [cells_length]
    unfold radius
    omega
  · intro j hj
    obtain ⟨hp,hd⟩ := stage_agrees n (epoch j) (epoch_mono hj)
    exact ⟨hp.trans (returns j).1,hd.trans (returns j).2⟩

end LangtonsAnt.Shuttle
