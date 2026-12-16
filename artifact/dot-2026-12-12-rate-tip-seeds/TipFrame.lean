import TipCrop

/-!
# Regenerating historical record edges from translated positions in a fresh box
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

/-- A lower bound on opposite-wall clearance, with exact leading edges. -/
structure Frame (r : View) (T m : Nat) (X Y : Int) : Prop where
  east : r.hi T=X
  south : r.yaw.lo T=Y
  west : r.lo T≤X-↑m
  north : Y+↑m≤r.yaw.hi T

def Copies (r : View) (T n : Nat) (s : State) (A B : Int) :=
  ∀ j≤n, (run r.s (T+j)).pos=((run s j).pos.1-A,(run s j).pos.2-B)

variable {r : View} {m T d w n j : Nat} {X Y A B : Int} {s : State} {b : Bool}

theorem Frame.seeded (hd : d≤m) : Frame (seed m d w) 0 m 0 0 := by
  constructor
  · change max (0:Int) 0=0;omega
  · change -max (-(0:Int)) (-↑d)=0;omega
  · change -max (- -↑m) (-(0:Int))≤0-↑m;omega
  change (0:Int)+↑m≤max (↑m) ↑d;omega

theorem Frame.rest (h : Frame r T m X Y)
    (hx : X-↑m≤r.x (T+1) ∧ r.x (T+1)≤X)
    (hy : Y≤r.yaw.x (T+1) ∧ r.yaw.x (T+1)≤Y+↑m) :
    ¬r.front T ∧ Frame r (T+1) m X Y := by
  have he := r.edge_step T
  have hf := r.yaw.edge_step T
  cases h
  rw [View.front_iff]
  unfold View.crosses
  exact ⟨by omega,by constructor <;> omega⟩

theorem Frame.advance (h : Frame r T m X Y)
    (hx : nextX b X-↑m≤r.x (T+1) ∧ r.x (T+1)≤nextX b X)
    (hy : nextY b Y≤r.yaw.x (T+1) ∧ r.yaw.x (T+1)≤nextY b Y+↑m)
    (ha : if !b then r.yaw.x (T+1)=nextY b Y else r.x (T+1)=nextX b X) :
    r.front T ∧ Frame r (T+1) m (nextX b X) (nextY b Y) := by
  have he := r.edge_step T
  have hf := r.yaw.edge_step T
  cases h
  rw [View.front_iff]
  unfold View.crosses
  cases b <;> simp only [nextX,nextY,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ite_true,ite_false] at hx hy ha ⊢ <;> exact ⟨by omega,by constructor <;> omega⟩

theorem Copies.bounds (e : Copies r T n s A B) (h : Interval m b s X Y)
    (hj : j<delay m) (hn : j≤n) :
    (X-A-↑m≤r.x (T+j) ∧ r.x (T+j)≤X-A) ∧
    (Y-B≤r.yaw.x (T+j) ∧ r.yaw.x (T+j)≤Y-B+↑m) := by
  have hc := h.depth hj
  have hi := h.inside j hj
  unfold u v at hc
  rw [View.yaw_x,View.x,e j hn]
  dsimp only
  omega

theorem Copies.tail (e : Copies r T (delay m*(n+1)) s A B) :
    Copies r (T+delay m) (delay m*n) (run s (delay m)) A B := by
  intro j hj
  rw [Nat.add_assoc,←run_add]
  exact e _ (by rw [Nat.mul_succ];omega)

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Frame.seeded
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Frame.rest
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Frame.advance
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Copies.bounds
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Copies.tail
