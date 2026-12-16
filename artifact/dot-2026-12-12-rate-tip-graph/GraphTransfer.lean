import GraphScan

/-!
# Identical finite traces suffice in translated boxes
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

def Shadows (s t : State) (X Y : Int) (n : Nat) :=
  ∀ j≤n, (run t j).pos=((run s j).pos.1-X,(run s j).pos.2-Y) ∧ (run t j).dir=(run s j).dir

variable {m n j : Nat} {s t : State} {X Y A B : Int} {b : Bool}

theorem Shadows.tail (e : Shadows s t X Y (delay m*(n+1))) :
    Shadows (run s (delay m)) (run t (delay m)) X Y (delay m*n) := by
  intro j hj
  rw [←run_add,←run_add]
  exact e _ (by rw [Nat.mul_succ];omega)

theorem Shadows.same (e : Shadows s t X Y (delay m*n)) :
    scan m n b t (A-X) (B-Y)=scan m n b s A B := by
  induction n generalizing b s t A B with
  | zero => rfl
  | succ n ih =>
    have hin : inBox m t (A-X) (B-Y)=inBox m s A B := by
      rw [Bool.eq_iff_iff,box_iff,box_iff]
      constructor <;> intro h j hj <;> specialize h j hj <;>
        simp only [(e j (by rw [Nat.mul_succ];omega)).1] at h ⊢ <;> omega
    have hx : nextX b (A-X)=nextX b A-X := by cases b <;> simp [nextX] <;> omega
    have hy : nextY b (B-Y)=nextY b B-Y := by cases b <;> simp [nextY] <;> omega
    have hd := e (delay m) (by rw [Nat.mul_succ];omega)
    have ha : arrive (!b) (run t (delay m)) (nextX b A-X) (nextY b B-Y)=
        arrive (!b) (run s (delay m)) (nextX b A) (nextY b B) := by
      rw [Bool.eq_iff_iff,arrive_iff,arrive_iff,hd.1,hd.2]
      dsimp only
      apply and_congr_right;intro
      split <;> omega
    rw [scan,scan,hin,hx,hy,ha,ih e.tail]

theorem Walls.of_eastern (h : Interval m false s X Y) : Walls s X Y := by
  intro z hz;exact outside h _ (by omega)

theorem copy_iff (e : Shadows s (sample m (address m s X Y)).s X Y (delay m*n))
    (h : Interval m false s X Y) :
    Trail m false (sample m (address m s X Y)).s 0 0 n ↔ Trail m false s X Y n := by
  have hh := e.same (A:=X) (B:=Y) (b:=false)
  rw [Int.sub_self,Int.sub_self] at hh
  rw [←scan_iff (sample_start _ _) (sample_walls _ _),
    ←scan_iff h.toStart (Walls.of_eastern h),hh]

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.Shadows.tail
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.Shadows.same
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.Walls.of_eastern
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.copy_iff
