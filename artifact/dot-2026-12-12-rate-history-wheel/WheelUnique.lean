import WheelMarks

/-!
# No coincident families or shortened nonzero cycles
-/
namespace LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

variable {m n : Mode} {j k q : Nat}

theorem full_only (hj : j<104) : Mixed (view pulse m j) ↔ m=.full := by
  cases m
  · have h := choose_marker .full hj
    exact ⟨fun _ => rfl,fun _ => mixed_of_pair h.1 h.2 (by rw [lag];omega)⟩
  · rw [show Mode.even=parity 0 by rfl,view_slice]
    exact ⟨fun h => (slice_single _ _ h).elim,fun e => by contradiction⟩
  rw [show Mode.odd=parity 1 by rfl,view_slice]
  exact ⟨fun h => (slice_single _ _ h).elim,fun e => by contradiction⟩

theorem halves_ne (hj : j<104) (k : Nat) :
    view pulse .even j≠view pulse .odd k := by
  intro h
  have g := choose_marker .even hj
  rw [h,Pair,lag,odd_marks,odd_marks] at g
  omega

theorem mode_unique (hj : j<104) (hk : k<104)
    (h : view pulse m j=view pulse n k) : m=n := by
  have g : m=.full ↔ n=.full := by rw [←full_only hj,h,full_only hk]
  cases m <;> cases n <;> simp at g ⊢
  · exact (halves_ne hj _ h).elim
  exact (halves_ne hk _ h.symm).elim

theorem unique (m n : Mode) (j k : Nat) (hj : j<104) (hk : k<104)
    (h : view pulse m j=view pulse n k) : m=n ∧ j=k := by
  obtain rfl := mode_unique hj hk h
  have g := choose_marker m hj
  rw [h,marker] at g
  have h' : cue m<104 := by cases m <;> decide
  exact ⟨rfl,by omega⟩

theorem cycle_iff (m : Mode) (hj : j<104) (q : Nat) :
    Cycle (view pulse m j) q ↔ 104∣q := by
  constructor
  · intro h
    let i := 104+cue m-j
    have g : Pair (view pulse m j) (lag m) i := choose_marker m hj
    have hg : Pair (view pulse m j) (lag m) (i+q) := by
      rw [Pair,h i,show i+q+lag m=i+lag m+q by omega,h]
      exact g
    rw [marker] at g hg
    omega
  rintro ⟨k,rfl⟩
  exact fun i => (view_cycle period (by decide) m j).mul i k

end LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel

#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.full_only
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.halves_ne
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.mode_unique
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.unique
#print axioms LangtonsAnt.FinitePassage.Span.History.TraceLimit.Wheel.cycle_iff
