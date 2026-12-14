import PoseLaw

/-!
# The elementary square criterion for pose costs

On each unit square exactly one directed lap is compatible with
the arrival axis class. The corrected site costs and the original
pose costs have identical sum on that lap.
-/
namespace LangtonsAnt.ReadClock

def lap (a : Int) (J : Toll) (x y : Int) : Int :=
  if Across a (x+1,y+1) then
    J (x,y) .west + J (x+1,y) .south + J (x,y+1) .north + J (x+1,y+1) .east
  else
    J (x,y) .south + J (x+1,y) .east + J (x,y+1) .west + J (x+1,y+1) .north

def LapRule (m a : Int) (J : Toll) : Prop := ∀ x y, m ∣ 4 * lap a J x y

theorem white_lap {a x y : Int} (h : Across a (x+1,y+1)) :
    Allowed a (x,y) .west ∧ Allowed a (x+1,y) .south ∧
    Allowed a (x,y+1) .north ∧ Allowed a (x+1,y+1) .east := by
  simp [Allowed,Across,weight,Direction.horizontal] at h ⊢
  omega

theorem black_lap {a x y : Int} (h : ¬ Across a (x+1,y+1)) :
    Allowed a (x,y) .south ∧ Allowed a (x+1,y) .east ∧
    Allowed a (x,y+1) .west ∧ Allowed a (x+1,y+1) .north := by
  simp [Allowed,Across,weight,Direction.horizontal] at h ⊢
  omega

theorem lap_flat (a : Int) (J : Toll) (x y : Int) :
    lap a J x y = flat a J (x,y) + flat a J (x+1,y) +
      flat a J (x,y+1) + flat a J (x+1,y+1) := by
  unfold lap
  split
  · rename_i h
    obtain ⟨hu,hv,hw,hz⟩ := white_lap h
    have u := flatten J _ _ hu .north
    have v := flatten J _ _ hv .west
    have w := flatten J _ _ hw .east
    have z := flatten J _ _ hz .south
    simp [move] at u v w z
    omega
  · rename_i h
    obtain ⟨hu,hv,hw,hz⟩ := black_lap h
    have u := flatten J _ _ hu .east
    have v := flatten J _ _ hv .north
    have w := flatten J _ _ hw .south
    have z := flatten J _ _ hz .west
    simp [move] at u v w z
    omega

theorem lap_test (m a : Int) (J : Toll) :
    LapRule m a J ↔ SquareRule m (flat a J) := by
  simp only [LapRule,SquareRule,lap_flat]

theorem pose_iff (m a : Int) (J : Toll) :
    (∃ W P, PoseLaw m a J W P) ↔ LapRule m a J :=
  (pose_classification m a J).trans (lap_test m a J).symm

theorem every_pose_four (a : Int) (J : Toll) : LapRule 4 a J :=
  fun _ _ => ⟨_,rfl⟩

theorem read_four (J : Toll) (s : State) (n : Nat) {xs : List Point}
    (hd : xs.Nodup) (hc : BoardTrace.Covers s.board (run s n).board xs) :
    readPoseCost 4 J s (run s n).board xs = poseTotal J s n % 4 :=
  readPoseCost_run s n hd hc ((lap_test _ _ _).mp (every_pose_four _ _))

end LangtonsAnt.ReadClock
