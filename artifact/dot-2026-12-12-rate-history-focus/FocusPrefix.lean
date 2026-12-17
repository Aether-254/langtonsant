import FocusSplit

/-!
# One hundred initial bits uniquely determine a promised target
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

variable {u v w : Nat → Bool} {j n : Nat}

theorem cycle (h : w ∈ atlas) : Cycle w 104 := by
  rcases in_catalogue.mp h with rfl|⟨m,j,_,rfl⟩
  · exact fun _ => rfl
  exact view_cycle period (by decide) _ _

theorem block (hu : u ∈ atlas) (hv : v ∈ atlas) (h : Same u v 104) : u=v := by
  funext i
  rw [←(cycle hu).reduce i,←(cycle hv).reduce i]
  exact h _ (Nat.mod_lt _ (by decide))

theorem same_full (hj : j<104) (hw : w ∈ atlas)
    (h : Same (view pulse .full j) w 100) : view pulse .full j=w := by
  have hc := (full_cross hj).transfer h
  rcases classify hw with rfl|ht|⟨k,hk,rfl⟩
  · exact (silent_plain hc).elim
  · exact (no_cross ht hc).elim
  rw [full_unique hj hk h]

theorem at_hundred (hu : u ∈ atlas) (hv : v ∈ atlas) (h : Same u v 100) :
    u=v := by
  rcases classify hu with rfl|ht|⟨j,hj,rfl⟩
  · rcases classify hv with rfl|hg|⟨k,hk,rfl⟩
    · rfl
    · exact (silent_twin hg h.flip).elim
    exact (same_full hk hu h.flip).symm
  · rcases classify hv with rfl|hg|⟨k,hk,rfl⟩
    · exact (silent_twin ht h).elim
    · exact block hu hv (twin_unique h ht hg)
    exact (same_full hk hu h.flip).symm
  exact same_full hj hv h

theorem enough (hn : 100≤n) (hu : u ∈ atlas) (hv : v ∈ atlas) (h : Same u v n) :
    u=v := at_hundred hu hv (fun _ hi => h _ (Nat.lt_of_lt_of_le hi hn))

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.cycle
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.block
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.same_full
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.at_hundred
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.Focus.enough
