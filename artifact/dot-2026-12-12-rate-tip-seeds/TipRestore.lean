import TipFrame

/-!
# Exact alternating records, including the terminal mark
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

variable {r : View} {m T n : Nat} {X Y A B : Int} {s : State} {b : Bool}

theorem Copies.silent (e : Copies r T (delay m*(n+1)) s A B)
    (h : Interval m b s X Y) (f : Frame r T m (X-A) (Y-B)) :
    (∀ j, j+1<delay m → ¬r.front (T+j)) ∧
      Frame r (T+2*m) m (X-A) (Y-B) := by
  have inside (j : Nat) (hj : j<delay m) := e.bounds h hj (by rw [Nat.mul_succ];omega)
  have keeps (j : Nat) (hj : j<delay m) : Frame r (T+j) m (X-A) (Y-B) := by
    induction j with
    | zero => exact f
    | succ j ih =>
      have hk := inside _ hj
      rw [←Nat.add_assoc] at hk ⊢
      exact ((ih (by omega)).rest hk.1 hk.2).2
  refine ⟨?_,keeps _ (Nat.lt_succ_self _)⟩
  intro j hj
  have hk := inside _ hj
  rw [←Nat.add_assoc] at hk
  exact ((keeps j (by omega)).rest hk.1 hk.2).1

/-- No next-interval hypothesis. The last move keeps the transverse
coordinate of its departure and lands exactly on the expanded edge. -/
theorem Copies.beat (e : Copies r T (delay m*(n+1)) s A B)
    (h : Interval m b s X Y) (f : Frame r T m (X-A) (Y-B)) :
    r.front (T+2*m) ∧ Frame r (T+delay m) m (nextX b X-A) (nextY b Y-B) := by
  have he := (e.silent h f).2
  have hx := h.inside (2*m) (Nat.lt_succ_self _)
  have hy := h.depth (Nat.lt_succ_self (2*m))
  unfold u v at hy
  have ha := h.after.onEdge
  have hmove : (run s (delay m)).pos=move (run s (2*m)).pos (face (!b)) := by
    rw [←h.after.heading];rfl
  rw [hmove] at ha
  have hx' : nextX b X-A=nextX b (X-A) := by cases b <;> simp [nextX] <;> omega
  have hy' : nextY b Y-B=nextY b (Y-B) := by cases b <;> simp [nextY] <;> omega
  rw [hx',hy',delay,←Nat.add_assoc]
  have hc : r.x (T+2*m+1)=(move (run s (2*m)).pos (face (!b))).1-A ∧
      r.yaw.x (T+2*m+1)=(move (run s (2*m)).pos (face (!b))).2-B := by
    rw [Nat.add_assoc,←delay,View.yaw_x,View.x,e (delay m) (by rw [Nat.mul_succ];omega),hmove]
    exact ⟨rfl,rfl⟩
  apply Frame.advance he <;>
    cases b <;> simp only [face,move,nextX,nextY,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false] at ha hc ⊢ <;> omega

theorem Copies.restore (p : Trail m b s X Y n) (e : Copies r T (delay m*n) s A B)
    (f : Frame r T m (X-A) (Y-B)) (i : Nat) (hi : i<n) :
    r.front (T+delay m*i+2*m) ∧ ∀ j, j+1<delay m → ¬r.front (T+delay m*i+j) := by
  induction p generalizing T i with
  | empty => omega
  | @add b s X Y n h p ih =>
    cases i with
    | zero => exact ⟨(e.beat h f).1,(e.silent h f).1⟩
    | succ i =>
      rw [Nat.mul_succ,show T+(delay m*i+delay m)=T+delay m+delay m*i by omega]
      exact ih e.tail (e.beat h f).2 i (by omega)

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Copies.silent
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Copies.beat
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Copies.restore
