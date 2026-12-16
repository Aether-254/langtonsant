import FringePump

/-!
# Transporting trails across a translation while regenerating both white walls
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

def Walls (s : State) (X Y : Int) := ∀ p : Point, X<p.1 ∨ p.2<Y → s.board p=false

def Follows (s t : State) (A B : Int) := ∀ j : Nat,
  (run t j).pos=((run s j).pos.1+A,(run s j).pos.2+B) ∧ (run t j).dir=(run s j).dir

variable {m n : Nat} {s t : State} {X Y A B : Int} {b : Bool}

theorem Walls.kept (h : Walls s X Y)
    (hi : ∀ j<n, (run s j).pos.1≤X ∧ Y≤(run s j).pos.2) :
    Walls (run s n) X Y := by
  intro p hp
  induction n with
  | zero => exact h p hp
  | succ n ih =>
    have ha := hi n (Nat.lt_succ_self _)
    have he : p≠(run s n).pos := by intro e;rw [e] at hp;omega
    change flip (run s n).board (run s n).pos p=_
    rw [flip_other _ he]
    exact ih (fun j hj => hi j (by omega))

theorem Follows.tail (h : Follows s t A B) (n : Nat) :
    Follows (run s n) (run t n) A B := by
  intro j
  simp only [←run_add]
  exact h (n+j)

/-- Only the initial translated pose, trace relation and white
half-planes are used; off-trajectory ink need not be copied. -/
theorem transport (p : Trail m b s X Y n) (e : Follows s t A B)
    (hs : Start b t (X+A) (Y+B)) (hw : Walls t (X+A) (Y+B)) :
    Trail m b t (X+A) (Y+B) n := by
  induction p generalizing t with
  | empty => exact .empty
  | @add b s X Y n h p ih =>
    have hi : ∀ j<delay m, (run t j).pos.1≤X+A ∧ Y+B≤(run t j).pos.2 := by
      intro j hj
      rw [(e j).1]
      have := h.inside j hj
      dsimp only;omega
    have hv := hw.kept hi
    have hx : nextX b (X+A)=nextX b X+A := by cases b <;> simp [nextX] <;> omega
    have hy : nextY b (Y+B)=nextY b Y+B := by cases b <;> simp [nextY] <;> omega
    have ha : Start (!b) (run t (delay m)) (nextX b (X+A)) (nextY b (Y+B)) := by
      refine ⟨(e _).2.trans h.after.heading,?_,?_⟩
      · have hh := h.after.onEdge
        rw [(e _).1,hx,hy]
        cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,
          ite_false] at hh ⊢ <;> omega
      intro z hz
      apply hv
      cases b <;> simp only [nextX,nextY,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        ite_true,ite_false] at hz <;> omega
    apply Trail.add ⟨hs,hi,ha⟩
    rw [hx,hy] at ha ⊢
    apply ih (e.tail _) ha
    intro z hz
    apply hv
    cases b <;> simp only [nextX,nextY,Bool.false_eq_true,ite_true,ite_false] at hz <;> omega

theorem truncate {a : Nat} (p : Trail m b s X Y n) (ha : a≤n) :
    Trail m b s X Y a := by
  induction p generalizing a with
  | empty => rw [show a=0 by omega];exact .empty
  | add h _ ih =>
    cases a with
    | zero => exact .empty
    | succ a => exact .add h (ih (by omega))

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Walls.kept
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Follows.tail
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.transport
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.truncate
