import FoldStart

/-!
# Finite height alphabet of the folded controller

For drift (m,d), the quantity m*y-d*x is invariant under translation.
Between two equal-axis observations, each pair of steps changes it by
at most m+|d|. The shorter direction of the period then bounds the
height difference at any two launches. This argument uses neither
a prior strip assumption nor a minimum-period hypothesis.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def rank (v p : Point) := v.1*p.2-v.2*p.1
def width (v : Point) : Int := v.1+(v.2.natAbs:Int)
private def bonus (v : Point) (s : State) : Int :=
  if s.dir.horizontal then v.1-(v.2.natAbs:Int) else 0

variable {s : State} {v : Point} {X : Int} {T P i j n : Nat}

private theorem one (s : State) (hv : 0<v.1) :
    2*(rank v (step s).pos-rank v s.pos)+bonus v (step s) ≤ width v+bonus v s ∧
    2*(rank v s.pos-rank v (step s).pos)+bonus v (step s) ≤ width v+bonus v s := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [rank,width,bonus,step,hc,hd,move,turn,Direction.horizontal,
      Direction.left,Direction.right,Int.mul_add,Int.mul_sub] <;> omega

private theorem span (s : State) (hv : 0<v.1) (n : Nat) :
    2*(rank v (run s n).pos-rank v s.pos)+bonus v (run s n) ≤ (n:Int)*width v+bonus v s ∧
    2*(rank v s.pos-rank v (run s n).pos)+bonus v (run s n) ≤ (n:Int)*width v+bonus v s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := one (run s n) hv
    rw [run_succ,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

private theorem jump_rank (h : HighwayFrom s T P v) (hi : T≤i) :
    rank v (run s (i+P)).pos=rank v (run s i).pos := by
  rw [(h i hi).1]
  simp only [rank,Int.mul_add,Int.mul_comm v.2 v.1]
  omega

private theorem lap_rank (h : HighwayFrom s T P v) (hi : T≤i) (k : Nat) :
    rank v (run s (i+P*k)).pos=rank v (run s i).pos ∧
    (run s (i+P*k)).dir=(run s i).dir := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,jump_rank h (by omega),(h (i+P*k) (by omega)).2]
    exact ih

private theorem ordered_rank (h : HighwayFrom s T P v) (hp : 0<P) (hv : 0<v.1)
    (hi : T≤i) (hij : i≤j) (hd : (run s i).dir=(run s j).dir) :
    4*(rank v (run s i).pos-rank v (run s j).pos)≤(P:Int)*width v ∧
    4*(rank v (run s j).pos-rank v (run s i).pos)≤(P:Int)*width v := by
  let k := (j-i)/P
  let t := i+P*k
  have hj := Nat.div_add_mod (j-i) P
  have hmod := Nat.mod_lt (j-i) hp
  have ht : i≤t := by dsimp [t];omega
  have hle : t≤j := by dsimp [t,k];omega
  have hlt : j<t+P := by dsimp [t,k];omega
  obtain ⟨hr,hd'⟩ := lap_rank h hi k
  change rank v (run s t).pos=rank v (run s i).pos at hr
  change (run s t).dir=(run s i).dir at hd'
  have h₁ := span (run s t) hv (j-t)
  have h₂ := span (run s j) hv (t+P-j)
  rw [←run_add,show t+(j-t)=j by omega] at h₁
  rw [←run_add,show j+(t+P-j)=t+P by omega,jump_rank h (by omega)] at h₂
  simp only [bonus,(h t (by omega)).2,hd',hd,hr] at h₁ h₂
  have he : ((j-t:Nat):Int)*width v+((t+P-j:Nat):Int)*width v=(P:Int)*width v := by
    rw [←Int.add_mul,←Int.natCast_add,show j-t+(t+P-j)=P by omega]
  omega

theorem Panel.height_bound (h : Panel s T P v X)
    (hi : Crossing X s i) (hj : Crossing X s j) :
    4*(v.1*(row s i-row s j))≤(P:Int)*width v := by
  have hit : T≤i+1 := Nat.le_of_not_lt (fun ht => Int.not_le_of_gt (h.far _ (by omega)) hi.2)
  have hjt : T≤j+1 := Nat.le_of_not_lt (fun ht => Int.not_le_of_gt (h.far _ (by omega)) hj.2)
  obtain ⟨hxi,hdi⟩ := crossing_pose hi
  obtain ⟨hxj,hdj⟩ := crossing_pose hj
  have he : rank v (run s (i+1)).pos-rank v (run s (j+1)).pos=v.1*(row s i-row s j) := by
    simp only [rank,row,hxi,hxj,Int.mul_sub]
    omega
  rw [←he]
  rcases Nat.le_total (i+1) (j+1) with h₁|h₂
  · exact (ordered_rank h.shift h.period h.advance hit h₁ (hdi.trans hdj.symm)).1
  · exact (ordered_rank h.shift h.period h.advance hjt h₂ (hdj.trans hdi.symm)).2

theorem Panel.half_height (h : Panel s T P v X)
    (hd : (v.2.natAbs:Int)≤v.1) (hi : Crossing X s i) (hj : Crossing X s j) :
    2*(row s i-row s j)≤(P:Int) := by
  have hu := h.height_bound hi hj
  have hw : width v≤v.1+v.1 := by unfold width;omega
  have hh := Int.mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg P)
  rw [Int.mul_add,Int.mul_comm (P:Int) v.1] at hh
  apply Int.le_of_mul_le_mul_left _ h.advance
  rw [←Int.mul_assoc,Int.mul_comm v.1 2,Int.mul_assoc]
  omega

theorem row_even (hi : Crossing X s i) (hj : Crossing X s j) :
    (row s i-row s j)%2=0 := by
  have hu := (axisParity_run s (i+1)).trans (axisParity_run s (j+1)).symm
  obtain ⟨hxi,hdi⟩ := crossing_pose hi
  obtain ⟨hxj,hdj⟩ := crossing_pose hj
  simp only [axisParity,weight,hdi,hdj,hxi,hxj] at hu
  simp only [row,hxi,hxj]
  omega

#print axioms Panel.height_bound
#print axioms Panel.half_height
#print axioms row_even

end LangtonsAnt.FreshPieces.Fold
