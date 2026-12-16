import TipModel

/-!
# The eastern diagonal: a unique read with a forced color
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

variable {m j i n : Nat} {s : State} {X Y : Int}

/-- The elapsed horizontal budget and remaining vertical budget are
both tight at the outer diagonal. -/
theorem time (h : Interval m false s X Y) (hj : j<delay m)
    (hd : u X (run s j).pos + v Y (run s j).pos=↑m) :
    2*u X (run s j).pos=↑j := by
  have hc := h.cone hj
  simp only [Bool.false_eq_true,ite_false,delay] at hc
  unfold delay at hj
  omega

theorem west (h : Interval m false s X Y) (hj : j<delay m)
    (hd : u X (run s j).pos + v Y (run s j).pos=↑m)
    (hu : 0<u X (run s j).pos) :
    (run s j).dir=.west := by
  have ht := time h hj hd
  cases j with
  | zero => omega
  | succ j =>
    have hc := h.cone (show j<delay m by omega)
    simp only [Bool.false_eq_true,ite_false] at hc
    have hx : (run s (j+1)).pos.1<(run s j).pos.1 := by
      unfold u at ht hc;omega
    change (move (run s j).pos (run s (j+1)).dir).1<_ at hx
    cases he : (run s (j+1)).dir <;> simp only [he,move] at hx <;> first | rfl | omega

theorem south (h : Interval m false s X Y) (hj : j<delay m)
    (hd : u X (run s j).pos + v Y (run s j).pos=↑m) :
    (run s (j+1)).pos.2<(run s j).pos.2 := by
  have ht := time h hj hd
  by_cases hk : j+1<delay m
  · have hc := h.cone hk
    simp only [Bool.false_eq_true,ite_false,delay] at hc
    unfold v at hd hc
    unfold delay at hk
    omega
  have ha := h.after.onEdge
  change (run s (delay m)).pos.2=Y-1 at ha
  have := (h.inside j hj).2
  rw [show j+1=delay m by omega,ha]
  omega

theorem black (h : Interval m false s X Y) (hj : j<delay m)
    (hd : u X (run s j).pos + v Y (run s j).pos=↑m)
    (hu : 0<u X (run s j).pos) :
    (run s j).board (run s j).pos=true := by
  have he := west h hj hd hu
  have hs := south h hj hd
  cases hb : (run s j).board (run s j).pos
  · simp only [run_succ,step,hb,he,turn,Bool.false_eq_true,ite_false,Direction.right,move] at hs
    omega
  rfl

theorem first_black (h : Interval m false s X Y) (hj : j<delay m)
    (hd : u X (run s j).pos + v Y (run s j).pos=↑m)
    (hu : 0<u X (run s j).pos) :
    s.board (run s j).pos=true := by
  have ht := time h hj hd
  have fresh (i : Nat) (hi : i≤j) : (run s i).board (run s j).pos=s.board (run s j).pos := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hc := h.cone (show i<delay m by omega)
      simp only [Bool.false_eq_true,ite_false] at hc
      have he : (run s j).pos≠(run s i).pos := by
        intro e;rw [e] at ht;omega
      change flip (run s i).board (run s i).pos (run s j).pos=_
      rw [flip_other _ he,ih (by omega)]
  rw [←fresh j (Nat.le_refl _)]
  exact black h hj hd hu

/-- After that first gap the entire old fringe is behind the active
guard. No assertion about actual visits beyond the supplied trail. -/
theorem strict_later (p : Trail m false s X Y n)
    (hj : delay m≤j) (hn : j<delay m*n) :
    (run s j).pos.2-(run s j).pos.1<Y-X+↑m := by
  cases p with
  | empty => simp at hn
  | @add _ _ _ _ n _ a =>
    rw [Nat.mul_succ] at hn
    have hh := query a (j-delay m) (by omega)
    rw [←run_add,Nat.add_sub_of_le hj] at hh
    simp only [nextX,nextY,Bool.false_eq_true,ite_false] at hh
    omega

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.time
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.west
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.south
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.black
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.first_black
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.strict_later
