import GraphTransfer

/-!
# The third lookahead gap supplies a genuine entry to the next reduced state
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

variable {m n j : Nat} {s t : State} {X Y : Int}

theorem next_mirror (e : Mirror m s t X Y) (h : t.pos.2-t.pos.1<↑m) :
    Mirror m (step s) (step t) X Y := by
  have hz : (X+t.pos.1,Y+t.pos.2)=s.pos := by
    rw [e.pos]
    exact Prod.ext (by dsimp only;omega) (by dsimp only;omega)
  have hc := e.ink _ h
  rw [hz] at hc
  constructor
  · simp only [step,hc,e.dir]
    rw [e.pos]
    cases turn (s.board s.pos) s.dir <;> simp [move] <;> omega
  · simp only [step,hc,e.dir]
  intro p hp
  have he : p=t.pos ↔ (X+p.1,Y+p.2)=s.pos := by
    constructor
    · intro a;rw [a];exact hz
    intro a
    rw [←hz] at a
    rw [Prod.mk.injEq] at a
    exact Prod.ext (by omega) (by omega)
  simp only [step,flip,he,e.ink p hp]

theorem from_actual (h : Interval m false s X Y) (hm : 0<m)
    (p : Trail m false s X Y n) (hj : j≤delay m*n) :
    Mirror m (run s j) (run (sample m (address m s X Y)).s j) X Y := by
  cases n with
  | zero =>
    have hh : j=0 := by omega
    exact mirror (.add h .empty) (by decide) (code_address h hm).2 (by omega)
  | succ n => exact mirror p (by omega) (code_address h hm).2 hj

/-- A reduced image alone cannot certify the real first interval. The
extra physical interval at a previous edge's endpoint is used here.
After that gap the active queries lie strictly below the old diagonal. -/
theorem from_image (h : Interval m false s X Y) (hm : 0<m)
    (p : Trail m false (sample m (address m s X Y)).s 0 0 n) (hj : j≤delay m*n) :
    Mirror m (run s j) (run (sample m (address m s X Y)).s j) X Y := by
  induction j with
  | zero => exact from_actual h hm (.add h .empty) (Nat.zero_le _)
  | succ j ih =>
    by_cases he : j<delay m
    · exact from_actual h hm (.add h .empty) (by omega)
    have hh := strict_later p (Nat.le_of_not_gt he) hj
    rw [Int.sub_self,Int.zero_add] at hh
    exact next_mirror (ih (by omega)) hh

theorem image_iff (h : Interval m false s X Y) (hm : 0<m) :
    Trail m false (sample m (address m s X Y)).s 0 0 n ↔ Trail m false s X Y n := by
  constructor
  · intro p
    apply (copy_iff _ h).mp p
    intro j hj
    have e := from_image h hm p hj
    exact ⟨e.pos,e.dir⟩
  intro p
  apply (copy_iff _ h).mpr p
  intro j hj
  have e := from_actual h hm p hj
  exact ⟨e.pos,e.dir⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.next_mirror
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.from_actual
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.from_image
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.Graph.image_iff
