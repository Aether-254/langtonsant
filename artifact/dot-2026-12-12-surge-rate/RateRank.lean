import RateArm

/-!
# Rank discount for vertical travel

The remaining height is measured in groups of 2^k patch entries,
not in physical y-distance. A full vertical arm consumes at least
one group. This also works for patches with large empty gaps.
-/

namespace LangtonsAnt.RangePower.Surge.Rate
noncomputable section

def base (k : Nat) := 2^(k+6)

def slack (k : Nat) := (k+1)/2

def rank (A : List Point) (k : Nat) (y : Int) := (future A y).length / 2^k

def cost (A : List Point) (K k : Nat) (y : Int) (i : Nat) :=
  base k ^ i * (4^rank A k y * K)

variable {A : List Point} {K i j k : Nat} {x y z : Int}

theorem exact_base (k : Nat) : base k = 64*2^k := by
  rw [base,Nat.pow_add,Nat.mul_comm]

theorem base_pos (k : Nat) : 0<base k := Nat.pow_pos (by decide)

theorem stretch (hj : j≤k) (e : Nat) : span j * 2^e ≤ base k^(slack k + e) := by
  have hm := Nat.mul_le_mul (show k ≤ 2*slack k by unfold slack;omega)
    (show k+1≤k+6 by omega)
  rw [Nat.mul_assoc 2,Nat.mul_comm (slack k)] at hm
  rw [Nat.pow_add]
  apply Nat.mul_le_mul
  · apply Nat.le_trans (span_mono hj)
    rw [span,base,←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold tri;omega)
  · exact Nat.pow_le_pow_left (by
      rw [exact_base]
      have := Nat.pow_pos (n:=k) (show 0<2 by decide)
      omega) e

private theorem future_count (A : List Point) (y : Int) :
    (future A y).length = Root.Cone.count A (fun p => y≤p.2) := by
  unfold future Root.Cone.count
  congr 2
  funext p
  by_cases h : y≤p.2 <;> simp [h]

theorem rank_mono (A : List Point) (k : Nat) (hy : y≤z) : rank A k z ≤ rank A k y := by
  unfold rank
  rw [future_count,future_count]
  exact Nat.div_le_div_right (Root.Cone.mono _ (fun _ h => Int.le_trans hy h))

theorem rank_upper (A : List Point) (k : Nat) (y : Int) : rank A k y ≤ A.length/2^k :=
  Nat.div_le_div_right (List.length_filter_le _ _)

theorem rank_flip (A : List Point) (k : Nat) (y : Int) :
    rank (A.map reflect) k y = rank A k y := by
  unfold rank
  rw [future_count,future_count,Root.Cone.count_map]
  rfl

theorem consume (h : ∀ i : Nat, i ≤ 2^k → (x,y+i)∈A) :
    rank A k (y+↑(2^k : Nat)) + 1 ≤ rank A k y := by
  have hh (d : Nat) (hd : d≤2^k) :
      (future A (y+d)).length + d ≤ (future A y).length := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hm := Root.Cone.cost (P:=fun p => y+↑(d+1)≤p.2)
        (R:=fun p => y+↑d≤p.2) (h d (by omega)) (Int.le_refl _)
        (by dsimp only;omega) (by intro p hp;omega)
      rw [←future_count,←future_count] at hm
      have := ih (by omega)
      omega
  have hm := Nat.div_le_div_right (hh _ (Nat.le_refl _)) (c:=2^k)
  rw [Nat.add_div_right _ (Nat.pow_pos (by decide : 0<2))] at hm
  unfold rank
  exact hm

theorem cost_ge (A : List Point) (K k : Nat) (y : Int) (i : Nat) :
    K ≤ cost A K k y i :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<4)))
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (base_pos _)))

theorem cost_level (A : List Point) (K k : Nat) (y : Int) (h : i≤j) :
    cost A K k y i ≤ cost A K k y j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (base_pos _) h)

theorem cost_down (A : List Point) (K k i : Nat) (hy : y≤z) :
    cost A K k z i ≤ cost A K k y i :=
  Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (rank_mono _ _ hy)))

theorem cost_flip (A : List Point) (K k i : Nat) (y : Int) :
    cost (A.map reflect) K k y i = cost A K k y i := by rw [cost,cost,rank_flip]

theorem cost_add (A : List Point) (K k i j : Nat) (y : Int) :
    cost A K k y (i+j) = base k^j * cost A K k y i := by
  rw [cost,cost,Nat.pow_add,Nat.mul_comm (base k^i),Nat.mul_assoc]

theorem cost_next (A : List Point) (K k i : Nat) (y : Int) :
    cost A K k y (i+1) = 64*2^k * cost A K k y i := by
  rw [cost_add,Nat.pow_one,exact_base]

theorem cost_climb (K i : Nat) (h : ∀ j : Nat, j ≤ 2^k → (x,y+j)∈A) :
    4*cost A K k (y+↑(2^k : Nat)) i ≤ cost A K k y i := by
  have ht := Nat.pow_le_pow_right (by decide : 0<4) (consume h)
  rw [Nat.pow_succ,Nat.mul_comm _ 4] at ht
  unfold cost
  rw [Nat.mul_left_comm 4,←Nat.mul_assoc 4]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)

end
end LangtonsAnt.RangePower.Surge.Rate
